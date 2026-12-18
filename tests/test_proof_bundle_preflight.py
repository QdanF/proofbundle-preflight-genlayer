"""Local logic tests with a small GenVM mock.

Proves: pinned-URL enforcement, the deterministic scan (comments/strings
stripped, every violation bit, byte limits, JSON artifacts), verdict
derivation in code, that the LLM is never called for a BLOCKED bundle,
validator equivalence on the decision fields, bounded UNREACHABLE
retries, and the consumer is_pass gate.
Does NOT prove real GenVM consensus -- see deployment.json for the live
StudioNet run.
Run: python3 -m pytest tests/ -q  (or: python3 tests/test_proof_bundle_preflight.py)
"""
import json
import sys
import types
import typing
from pathlib import Path

# ---- GenVM mock -----------------------------------------------------------
mock = types.ModuleType("genlayer")


class Address:
    def __init__(self, value):
        self.as_hex = str(value).lower()

    def __eq__(self, other):
        return isinstance(other, Address) and self.as_hex == other.as_hex

    def __hash__(self):
        return hash(self.as_hex)


class UserError(Exception):
    pass


class Return:
    def __init__(self, calldata):
        self.calldata = calldata


STATE = {"sender": Address("0x" + "a" * 40), "llm_queue": [], "web": {}}


def _exec_prompt(prompt, response_format=None):
    assert "untrusted data" in prompt  # injection guard must be present
    if STATE["llm_queue"]:
        return STATE["llm_queue"].pop(0)
    return {"alignment": "ALIGNED", "rationale": "Claim matches the statement."}


def _run_nondet_unsafe(leader_fn, validator_fn):
    result = leader_fn()
    if not validator_fn(Return(result)):
        raise UserError("CONSENSUS_DISAGREE")
    return result


class Contract:
    def __new__(cls, *a, **k):
        obj = super().__new__(cls)
        for name, ann in typing.get_type_hints(cls).items():
            origin = typing.get_origin(ann)
            if origin is dict:
                setattr(obj, name, {})
            elif origin is list:
                setattr(obj, name, [])
            elif ann is int:
                setattr(obj, name, 0)
            elif ann is str:
                setattr(obj, name, "")
            elif ann is bool:
                setattr(obj, name, False)
        return obj


def _identity(fn=None, **k):
    return fn if fn else (lambda f: f)


class _Message:
    @property
    def sender_address(self):
        return STATE["sender"]


gl = types.SimpleNamespace(
    Contract=Contract,
    public=types.SimpleNamespace(view=_identity, write=_identity),
    message=_Message(),
    vm=types.SimpleNamespace(UserError=UserError, Return=Return,
                             run_nondet_unsafe=_run_nondet_unsafe),
    nondet=types.SimpleNamespace(
        exec_prompt=_exec_prompt,
        web=types.SimpleNamespace(
            render=lambda url, mode="text": STATE["web"].get(url, ""))),
    storage=types.SimpleNamespace(copy_to_memory=lambda x: x),
)
mock.gl = gl
mock.Address = Address
mock.TreeMap = dict
mock.DynArray = list
mock.allow_storage = lambda c: c
for n in ("u8", "u32", "u64", "u256", "i256", "bigint"):
    setattr(mock, n, int)
mock.__all__ = ["gl", "Address", "TreeMap", "DynArray", "allow_storage",
                "u8", "u32", "u64", "u256", "i256", "bigint"]
sys.modules["genlayer"] = mock
sys.path.insert(0, str(Path(__file__).parent.parent / "contracts"))

import proof_bundle_preflight as m  # noqa: E402

A = Address("0x" + "a" * 40)
PIN = "d" * 40
URL = f"https://raw.githubusercontent.com/example/proofs/{PIN}/artifact.json"
CLAIM = "Theorem result states that every natural number equals itself, nothing more."
CLEAN = """import Mathlib.Tactic
/- No sorry, no axiom, no native_decide in this file -- prose only. -/
-- admit is also just a word in this comment
def label : String := "sorry axiom unsafe"
theorem result (n : Nat) : n = n := by
  rfl
"""


def fresh(web=None, llm=None):
    STATE.update(sender=A, llm_queue=list(llm or []), web=dict(web or {}))
    return m.ProofBundlePreflight()


def register(c, url=URL, theorem="result", claim=CLAIM, max_a=65536, max_s=32768):
    return c.register_bundle(url, theorem, claim, max_a, max_s)


def expect_error(fn, needle=""):
    try:
        fn()
    except UserError as e:
        assert needle in str(e), (needle, e)
        return
    raise AssertionError("expected UserError containing %r" % needle)


def artifact(source=CLEAN, theorem="result", imports=("Mathlib.Tactic",)):
    return json.dumps({"version": 2, "imports": list(imports), "source": source,
                       "theorem": theorem, "dependencies": []})


def test_registration_validation_and_pinning():
    c = fresh()
    expect_error(lambda: register(c, url="https://raw.githubusercontent.com/e/p/main/a.json"),
                 "40-hex commit")
    expect_error(lambda: register(c, url="https://github.com/e/p/blob/main/a.lean"),
                 "40-hex commit")
    expect_error(lambda: register(c, url="http://example.com/a.lean"), "https")
    expect_error(lambda: register(c, theorem="not a name"), "identifier")
    expect_error(lambda: register(c, claim="short"), "claim")
    expect_error(lambda: register(c, max_a=10), "max_artifact_bytes")
    assert register(c) == 1
    b = json.loads(c.get_bundle(1))
    assert b["status"] == "REGISTERED" and b["max_artifact_bytes"] == 65536


def test_clean_json_artifact_passes_and_is_pass_pins_digest():
    c = fresh({URL: artifact()})
    register(c)
    assert c.audit(1) == "PASS_PREFLIGHT"   # comments/strings about sorry ignored
    a = json.loads(c.get_audit(1))
    assert a["mask"] == 0 and a["violations"] == [] and a["theorem_present"]
    assert a["import_count"] == 1 and a["alignment"] == "ALIGNED"
    assert a["artifact_bytes"] > a["source_bytes"] > 0
    assert c.is_pass(1, a["digest_sha256_fetched_text"])
    assert not c.is_pass(1, "0" * 64) and not c.is_pass(99, a["digest_sha256_fetched_text"])
    expect_error(lambda: c.audit(1), "already audited")


def test_sorry_blocks_without_calling_llm():
    bad = CLEAN.replace("  rfl", "  sorry")
    c = fresh({URL: artifact(bad)}, llm=[{"alignment": "ALIGNED", "rationale": "x"}])
    register(c)
    assert c.audit(1) == "BLOCKED"
    a = json.loads(c.get_audit(1))
    assert a["violations"] == ["SORRY"] and a["alignment"] == "NOT_CHECKED"
    assert STATE["llm_queue"], "LLM must not be called for a mechanical failure"
    assert not c.is_pass(1, a["digest_sha256_fetched_text"])


def test_every_mechanical_bit():
    src = ("axiom free_lunch : False\n"
           "theorem result : True := by\n"
           "  admit\n"
           "theorem other : True := by native_decide\n"
           "theorem third : True := by bv_decide\n"
           "unsafe def peek : Nat := 0\n")
    r = m._scan(src, "result", 65536, 32768)
    assert set(m._violation_names(r["mask"]).split(",")) == {
        "ADMIT", "AXIOM_DECL", "NATIVE_DECIDE", "BV_DECIDE", "UNSAFE"}
    assert m._scan(CLEAN, "missing_thm", 65536, 32768)["mask"] & m.BITS["THEOREM_MISSING"]
    assert m._scan('{"source": ', "result", 65536, 32768)["mask"] & m.BITS["MALFORMED_JSON"]
    r = m._scan(artifact(theorem="something_else"), "result", 65536, 32768)
    assert r["mask"] & m.BITS["THEOREM_FIELD_MISMATCH"]
    # The production failure this was built for: over a hard byte cap.
    big = CLEAN + "\n-- " + "x" * 70000
    r = m._scan(big, "result", 65536, 32768)
    assert r["mask"] & m.BITS["ARTIFACT_TOO_BIG"] and r["mask"] & m.BITS["SOURCE_TOO_BIG"]


def test_theorem_missing_and_plain_lean_source():
    lean = "https://example.com/pinned/proof.lean"
    c = fresh({lean: CLEAN})
    register(c, url=lean, theorem="not_here")
    assert c.audit(1) == "BLOCKED"
    assert json.loads(c.get_audit(1))["violations"] == ["THEOREM_MISSING"]
    register(c, url=lean)                    # non-JSON: whole text is the source
    assert c.audit(2) == "PASS_PREFLIGHT"
    a = json.loads(c.get_audit(2))
    assert a["artifact_bytes"] == a["source_bytes"] and a["import_count"] == 1


def test_overstated_and_unclear_are_overclaim_risk():
    for alignment in ("OVERSTATED", "UNCLEAR"):
        c = fresh({URL: artifact()},
                  llm=[{"alignment": alignment, "rationale": "Claim says more."}] * 2)
        register(c, claim="Theorem result proves the full continuum mass gap for all groups.")
        assert c.audit(1) == "OVERCLAIM_RISK"
        a = json.loads(c.get_audit(1))
        assert a["mask"] == 0 and a["alignment"] == alignment
        assert not c.is_pass(1, a["digest_sha256_fetched_text"])


def test_validator_must_agree_on_decision_fields():
    c = fresh({URL: artifact()}, llm=[
        {"alignment": "ALIGNED", "rationale": "Leader is happy."},
        {"alignment": "OVERSTATED", "rationale": "Validator is not."}])
    register(c)
    expect_error(lambda: c.audit(1), "CONSENSUS_DISAGREE")
    # Different rationale wording, same decision fields -> agreement.
    STATE["llm_queue"] = [{"alignment": "ALIGNED", "rationale": "Wording one."},
                          {"alignment": "ALIGNED", "rationale": "Completely other words."}]
    assert c.audit(1) == "PASS_PREFLIGHT"


def test_unreachable_retries_are_bounded_then_recover():
    c = fresh({URL: "404: Not Found"})
    register(c)
    assert c.audit(1) == "UNREACHABLE"
    STATE["web"][URL] = artifact()           # host comes back within the budget
    assert c.audit(1) == "PASS_PREFLIGHT"
    c2 = fresh({URL: ""})
    register(c2)
    for _ in range(m.MAX_ATTEMPTS):
        assert c2.audit(1) == "UNREACHABLE"
    expect_error(lambda: c2.audit(1), "already audited")


def test_statement_extraction_and_stats():
    code = m._strip_lean(CLEAN)
    st = m._extract_statement(code, "result")
    assert st.startswith("theorem result") and "rfl" not in st and "sorry" not in st
    assert m._extract_statement(code, "res") == ""      # no prefix matches
    c = fresh({URL: artifact()})
    register(c); register(c)
    c.audit(1)
    s = json.loads(c.get_stats())
    assert s["total_bundles"] == 2
    assert s["by_verdict"] == {"PASS_PREFLIGHT": 1, "PENDING": 1}
    assert s["violation_bits"]["SORRY"] == 1


if __name__ == "__main__":
    tests = [v for k, v in sorted(globals().items()) if k.startswith("test_")]
    for t in tests:
        t(); print("PASS", t.__name__)
    print(f"{len(tests)} tests passed")
