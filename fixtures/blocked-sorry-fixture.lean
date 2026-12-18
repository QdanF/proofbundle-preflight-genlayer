/- TEST FIXTURE -- deliberately broken, owned by this repository.

This file exists so the live ProofBundle Preflight contract can be shown
BLOCKING a bundle, not only passing one. It is not a proof, it claims
nothing, and nobody else's work is involved: the `sorry` below was put
here on purpose, in our own repo, and the bundle is registered on-chain
pinned to the commit that introduced it.

Note the word sorry also appears in this comment. The contract strips
Lean comments and strings before scanning, so only the real one counts. -/

def fixtureLabel : String := "sorry axiom native_decide -- string, not code"

theorem fixture_result (n : Nat) : n + 0 = n := by
  sorry
