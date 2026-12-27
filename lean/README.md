<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

**Partial formalization.** Lean verifies 24 supporting results and six conditional reductions. Theorems 1.1 and 1.2, including the conclusion for intermediate fields, remain unproved in Lean as stated. Two steps in the paper’s own argument remain assumptions.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Lean’s kernel checked the proofs | passed |
| nanoda | An independent proof checker checked the exported proofs | passed |
| Comparator | The 30 declarations match their formal statements | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_bsd_rank_cm_equivariant/

<!-- LIVE-LINKS-END -->

Theorem numbers as in version 1 of the paper.

The statements of Theorems 1.1 and 1.2 are unchanged in [version 2](../paper/bsd_rank_cm_equivariant_v2.pdf).

The supporting results include finite embedding counts, descent from coordinate degree one, Frobenius reciprocity and the deduction of equality from the cyclic inequalities. The [claim map](CLAIM_MAP.tsv) lists each result and its hypotheses.

Three reductions give the rank formula over CM fields, the equivariant rank formula over the base field and the formula over intermediate fields, given the respective arithmetic inputs. Three more give the corresponding deductions for abstract systems. The arithmetic applications still require two steps.

1. Establish the signed Euler sums and the simultaneous analytic bounds for the fields in the tower.
2. Construct the required directions and points with the prescribed local weights, support and character relations.

The [formal statements](BSDRankCM/Paper/Statements.lean) make the inputs explicit, including the finite-dimensionality assumptions. The [scope record](A4_LIMITATION_RECORD.md) explains what remains. No custom axioms are used. The examples test consistency of the abstract assumptions.

# `BSDRankCM` Lean 4 Library

This directory contains the Lean 4.35.0 (`mathlib` `56a00585`) library `BSDRankCM` (14 library source files + `PrintAxioms.lean`).

## Verification Commands

```bash
# 1. Verify frozen statement hashes, scan sources, build library, and audit all 30 mapped declarations
./scripts/check.sh

# 2. Check PrintAxioms directly
lake env lean PrintAxioms.lean

# 3. Independent kernel replay (native leanchecker + split-file readModuleDataParts full-export checkers)
./scripts/kernel_replay.sh
./scripts/kernel_replay.sh --test
```

See `WHAT_TO_READ.md`, `CLAIM_MAP.tsv`, `AUDIT.md`, and `A4_LIMITATION_RECORD.md` for details.
