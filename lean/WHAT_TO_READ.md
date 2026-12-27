# What to Read: `BSDRankCM` Lean 4 Formalization

This repository contains the Lean 4.35 (`mathlib` `56a00585`) formalization accompanying the manuscript *The Birch and Swinnerton-Dyer rank conjecture over CM fields and the equivariant rank formula for nonabelian extensions* (public `v1`, Zenodo record `25494520`).

## Repository Layout

- `lean/BSDRankCM/Defs/`: Focused definitions with zero `sorry` and zero custom axioms:
  - `CyclicSpan.lean`: class functions, induced characters, `charRep`, `complexifyRep`, `homDim`, `cyclicInducedSpan`.
  - `AnalyticEngine.lean`: `FunctionalEqOrderData`, `sym2Matrix`, `c2Sp1`/`c2UnitCircle`/`c2CircleNormalizer`, `rectDiff`, `returnTraceAvg`, `upperGainFactor`, `fourPairProfileQ`, `UpperComparisonProfileData`.
  - `DirectionAlgebra.lean`: scaled extension, quaternion Fourier transform, `quatToMat2`, `realCharProj`, `realCharStruct`, all four direction spaces (`QuatBimoduleSpace`, `SplitCMCommonEntrySpace`, `SplitCMMatrixSpace`, `CharBlockSpace`).
  - `DescentRelations.lean`: `horizontalMark`, `stdQuatUnit`, `DegreeOneCountingData`, `FrobeniusEquivarianceData`, `realRegProj`, `FieldRelationData`, `CharRelationData`.
  - `ArithmeticObjects.lean`: `IsCMField`, `IsTotallyRealOrCM`, `IsAlgebraicEndomorphism`, `HasGeometricCM`, `MordellWeilQ`, `mordellWeilRank`, `mwGaloisRep`, `HasOrderAtOne`, `IsAnalyticContinuationOfLSeries`, `IsArithmeticFrobeniusAt`, `twistedGoodLocalPoly`, `IsAnalyticContinuationOfTwistedLSeries`, and proved `analyticContinuation_ordAtOne_unique`, `hasOrderAtOne_mul`, `point_descends_of_coord_degree_one`, `split_place_fiber_count_lemma`.
  - `ExternalInputs.lean`: explicit concrete interfaces (`ArithmeticEquivariantInputs`, `ArithmeticCMInputs`) and abstract system interfaces (`EquivariantGaloisBSDSystem`, `CMCurveFieldSystem`).
- `lean/BSDRankCM/Proofs/`: Complete, `sorry`-free proofs of all 30 claims (`CyclicSpan.lean`, `AnalyticEngine.lean`, `DirectionAlgebra.lean`, `DescentRelations.lean`, `Witnesses.lean`, `PaperMain.lean`).
- `lean/BSDRankCM/Paper/Statements.lean`: All 30 headline and supporting theorem statements wired directly to their proofs.
- `lean/CLAIM_MAP.tsv`: Row-by-row map linking manuscript claims to Lean declarations and honest scope descriptions.
- `lean/A4_LIMITATION_RECORD.md`: Detailed Mathlib 4.35 capability audit explaining the two unformalized analytic-intersection / explicit-formula realization bridges packaged in `ArithmeticCMInputs` and `ArithmeticEquivariantInputs`.
- `lean/AUDIT.md` & `lean/PrintAxioms.lean`: Machine-generated kernel axiom audit confirming only `propext`, `Classical.choice`, and `Quot.sound`.
- `comparator/`: Standalone `Challenge.lean` (identical signatures, open `sorry` bodies) and `comparator.json` for `lake comparator` and `nanoda` kernel replay.

## How to Verify

From `lean/`:
```bash
./scripts/check.sh
```
This verifies `FROZEN_STATEMENTS_SHA256SUMS`, scans all Lean sources for forbidden constructs, builds the entire `BSDRankCM` library, and checks that `AUDIT.md` matches Lean's live `#print axioms` output across all 30 declarations in `CLAIM_MAP.tsv`.
