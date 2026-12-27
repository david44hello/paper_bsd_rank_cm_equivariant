# Audit Notes

- **Scope:** 30 mapped declarations in `CLAIM_MAP.tsv` (24 unconditional pure-Mathlib theorems + 6 conditional reduction theorems covering Theorem 1.1, Theorem 1.2 over base `F`, Theorem 1.2 over arbitrary intermediate `Y`, and their abstract system counterparts).
- **Edition alignment:** Checked against public `v1` (`bsd_rank_cm_equivariant_v1.tex`, Zenodo `25494520`).
  - Twisted L-function arithmetic-Frobenius convention (`v1` lines 110–113): formalized in `ArithmeticObjects.twistedGoodLocalPoly` (`det(I - a_p ρ(g) T + q_p ρ(g)² T²)`), reducing to Mathlib's `WeierstrassCurve.localPolynomial` for trivial `ρ`. At bad/ramified primes, Lean checks constant term `1` locally while the full inertia-invariant monodromy-kernel factor is supplied by `GoelGRH v6 §3.2`.
  - Concrete two-coordinate degree-one descent (`v1` lines 1432–1458): formalized in `point_coord_degree_one_descent` and bridged to `DegreeOneCountingData` in `concrete_point_descent_from_two_coord_counts`.
- **Axioms:** Zero custom `axiom` declarations anywhere in the repository. All 30 declarations depend only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), verified by `scripts/audit.py`, `PrintAxioms.lean`, and `lake comparator` + `nanoda`.
- **A4 library boundaries:** See `A4_LIMITATION_RECORD.md` for the exact Mathlib 4.35 (`56a00585`) capability audit and the two unformalized analytic-intersection / explicit-formula realization bridges explicitly parameterized in `ArithmeticCMInputs` and `ArithmeticEquivariantInputs`.
