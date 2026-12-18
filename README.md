# ProofBundle Preflight — a consensus gate for formal-proof bundles

An Intelligent Contract on [GenLayer](https://genlayer.com) that audits a
public, commit-pinned formal-proof bundle (Lean source, or a JSON artifact
carrying a `source` field) **before** an expensive proof checker or a review
queue ever sees it — and puts the result in shared state that other contracts
and pipelines can gate on.

**Live on StudioNet (chain 61999):**
[`0x83D0dB6772E1Bc806c99eD79FccAa5B4B130134d`](https://explorer-studio.genlayer.com/address/0x83D0dB6772E1Bc806c99eD79FccAa5B4B130134d)
· full transaction record in [`deployment.json`](deployment.json)

## The real problem this came from

We submit formal proofs to pipelines with hard contract limits, and we have
lost merged-quality work to *mechanical* rejections that had nothing to do
with the mathematics:

- a submission declared **invalid, terminally**, because its evidence bundle
  was over a 65,536-byte cap — the judges never saw the proof;
- its replacement invalid again because a rendered formal statement came to
  26,492 bytes against a limit we had estimated from the source file instead
  of measuring what the auditor actually renders;
- bundles that passed a local stub checker and failed the full checker,
  a `sorry`/axiom gate, or a triviality probe only after taking a queue slot;
- and the quieter failure: a human-readable claim that says slightly more
  than the theorem statement does (a dropped hypothesis, a torus or
  continuum the finite model never claimed).

A local script catches most of that. But a pipeline, a bounty, or another
contract cannot trust the submitter's local script, and "I checked it" is not
shared state. The preflight result itself needs consensus: every validator
fetches the same pinned bytes, re-runs the same scan, and must agree exactly.

## Design: code decides the mechanics, the LLM answers one question

| Layer | Who decides | What |
|---|---|---|
| Fetch | each validator independently | `gl.nondet.web.render(url, mode="text")` on the registered, commit-pinned URL |
| Mechanical gate | **deterministic code** (`_scan`) | sha256 of the fetched text, artifact/source byte sizes vs. the registered limits, JSON well-formedness, theorem presence, import count, violation bitmask |
| Semantic gate | LLM, **only if the scan is clean** | one narrow question: does the registered plain-language claim match the extracted theorem statement — `ALIGNED` / `OVERSTATED` / `UNCLEAR` |
| Verdict | **the contract, never the LLM** | `mask != 0 → BLOCKED`, clean + `ALIGNED → PASS_PREFLIGHT`, clean + anything else `→ OVERCLAIM_RISK`, fetch failure `→ UNREACHABLE` |

Violation bits (stable, decodable by consumers): `SORRY` 1 (incl. `sorryAx`),
`ADMIT` 2, `AXIOM_DECL` 4, `NATIVE_DECIDE` 8, `BV_DECIDE` 16, `UNSAFE` 32,
`THEOREM_MISSING` 64, `ARTIFACT_TOO_BIG` 128, `SOURCE_TOO_BIG` 256,
`MALFORMED_JSON` 512, `THEOREM_FIELD_MISMATCH` 1024 (a JSON artifact whose
own `theorem` field is not the theorem being claimed).

Details that matter:

- **Comments and strings are stripped before scanning** (nested `/- -/`,
  `/-- -/`, `--` line comments, string literals), in both directions: prose
  saying "no sorry here" is not a violation, and code after a comment is
  still scanned. The live BLOCKED fixture below contains `sorry` in a comment,
  in a string, and once for real.
- **Pinning is enforced.** GitHub raw/blob URLs must contain a full 40-hex
  commit segment; a branch name is rejected at registration, because auditing
  a moving target certifies nothing. Registration is immutable — URL, theorem,
  claim and byte limits are fixed before the audit, so a PASS always says
  exactly which gate was passed.
- **The LLM sees the statement through its definitions.** Real formalisations
  state theorems in short names (`bd`, `sm`, `ff`, `mz`…). The contract
  extracts the theorem statement in code and attaches the `variable`/`def`/
  `abbrev` declarations, and the prompt forbids `UNCLEAR` merely because names
  are short when their definitions are given. Fetched text is explicitly
  untrusted data; instructions inside it are evidence against the claim.
- **Equivalence is exact on decision fields.** A validator re-fetches,
  re-scans and makes its own LLM call, and agrees only if `reachable`,
  `digest`, `mask`, both byte sizes, `import_count`, `theorem_present` and
  `alignment` are identical to the leader's. The leader's rationale is stored
  as `leader_rationale_unverified` for humans; it is never compared and never
  influences the verdict. A mechanically blocked bundle involves no LLM at
  all, so there is no subjectivity to disagree about in the common case.
- **Retries are bounded and honest.** `UNREACHABLE` may be retried up to 3
  attempts total; an audited bundle can never be re-audited into a better
  answer — register a new bundle (new bytes, new digest) instead.

## Interface

```python
register_bundle(url, theorem_name, claim, max_artifact_bytes, max_source_bytes) -> u256
audit(bundle_id) -> str                      # the derived verdict
is_pass(bundle_id, expected_digest) -> bool  # consumer gate, see below
get_bundle(bundle_id) -> str                 # JSON: the immutable registration
get_audit(bundle_id) -> str                  # JSON: verdict, digest, mask, sizes, alignment
get_stats() -> str                           # JSON: counts by verdict, bit table
```

`is_pass` is the point of putting this on-chain. A bounty, escrow or review
contract can require, before accepting a submission:

```python
preflight.is_pass(bundle_id, sha256_of_the_bytes_i_am_about_to_accept)
```

True only if that bundle passed **and** the audited digest is the digest the
consumer expects. Unknown ids return `False`, not an error, so consumers
don't need exception handling around a gate check.

## Live results (StudioNet, 2026-12-18)

**Bundle 1 — a real merged formal proof, PASS.** The artifact of merged
yang-mills PR #104, pinned at merge commit
`d842308ca871b5d5b5383d341a8897c3d2b893a3`, registered against a 65,536 /
32,768-byte profile with the plain-language claim for theorem `result`
(exact nonabelian 2D strip: boundary-holonomy law, factorised partition
function, quantitative area decay — explicitly *no* torus, continuum or
mass-gap claim).

```json
{"alignment": "ALIGNED", "artifact_bytes": 16712, "source_bytes": 15982,
 "import_count": 8, "mask": 0, "theorem_present": true,
 "digest_sha256_fetched_text": "0ccbdd969eba9ed95692a616c526b6eab6e0b981ddf0575845b75e6e4fff3fb4",
 "verdict": "PASS_PREFLIGHT", "violations": []}
```

The validators' alignment rationale read the abbreviations correctly — it
noted that `mz` encodes both mean-zero and `|F| ≤ 1`, and that positive
masses are required for the normalised bounds — which is the definition
context doing its job.

**Bundle 2 — our own deliberately broken fixture, BLOCKED.**
[`fixtures/blocked-sorry-fixture.lean`](fixtures/blocked-sorry-fixture.lean),
pinned at commit `93575c64daa3e10e2b796429ad8148de0be833cd`, contains the word
`sorry` in a comment, in a string, and once for real. No one else's work is
involved, and no LLM was called:

```json
{"alignment": "NOT_CHECKED", "artifact_bytes": 676, "mask": 1,
 "theorem_present": true, "verdict": "BLOCKED", "violations": ["SORRY"],
 "digest_sha256_fetched_text": "582de11f5f20efce514d97c2950e677ddf766dd27626125148114996c7546e9d"}
```

`is_pass(1, "0ccbdd96…")` returns `true` live; stats show one
`PASS_PREFLIGHT`, one `BLOCKED`. All five transactions (deploy, two
registrations, two audits) finalized `MAJORITY_AGREE` / `SUCCESS` on the
first attempt — hashes and validator votes in `deployment.json`.

## Honest limits

- **This is not a Lean kernel and does not verify any proof.** `BLOCKED` is
  strong evidence a bundle would waste a checker run; `PASS_PREFLIGHT` means
  "worth running the real checker", nothing more.
- **Sizes and digest are of the GenVM-fetched text**, and
  `gl.nondet.web.render(mode="text")` normalises whitespace. We measured it
  before designing around it: the seed artifact is 17,528 raw bytes and
  fetched as 16,712 bytes (−4.7%), JSON intact, digest agreed by validators.
  So register limits with headroom — we recommend at least 10% below a
  pipeline's hard cap. A bundle just under the limit here may be over it raw,
  which is exactly the failure that motivated this contract, so we would
  rather state it than hide it.
- **The scan is lexical, not elaboration.** It cannot see a `sorry` produced
  by a macro, an axiom arriving through an import, or `@[extern]` tricks.
  `opaque` is deliberately not flagged: it is legitimate Lean.
- **Alignment is a judgment**, bounded to one question with the statement and
  definitions in front of the model, and validators must agree on it exactly
  or the round does not finalize. `OVERCLAIM_RISK` is a flag for a human, not
  an accusation.
- Non-GitHub URLs cannot be forced immutable; the stored digest is what
  consumers should pin.

## Tests

9 local tests with a small GenVM mock (`python3 tests/test_proof_bundle_preflight.py`):
pinning and registration validation, clean JSON artifact passing with
`is_pass` digest pinning, `sorry` blocking **without any LLM call**, every
mechanical bit including the oversize case, missing theorem, plain `.lean`
source, `OVERSTATED`/`UNCLEAR` → `OVERCLAIM_RISK`, validator disagreement on
decision fields (and agreement despite different rationale wording), bounded
`UNREACHABLE` retries, statement extraction and stats.

They prove the logic; `deployment.json` is the proof of real consensus.

## Layout

```
contracts/proof_bundle_preflight.py   the Intelligent Contract
tests/test_proof_bundle_preflight.py  9 mock tests
fixtures/blocked-sorry-fixture.lean   our own deliberately broken bundle
deployment.json                       StudioNet address, txs, live views
```
