-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BSDRankCM.Defs.CyclicSpan
public import BSDRankCM.Defs.AnalyticEngine
public import BSDRankCM.Defs.DirectionAlgebra
public import BSDRankCM.Defs.DescentRelations
public import BSDRankCM.Defs.ArithmeticObjects

@[expose] public section

namespace BSDRankCM

open scoped BigOperators TensorProduct

/-! ### Honest External-Input & Arithmetic-Realization Interfaces for Theorems 1.1 and 1.2

The library proves the following unconditional Mathlib-only helper theorems directly:
- `ArithmeticObjects`: identity-theorem uniqueness of entire analytic continuations and
  vanishing orders at `s = 1` (`analyticContinuation_ordAtOne_unique`, `hasOrderAtOne_mul`),
  concrete coordinate-degree descent on Mathlib's `WeierstrassCurve.Affine.Point`
  (`point_descends_of_coord_degree_one`), and completely split Galois fiber cardinality
  (`split_place_fiber_count_lemma`);
- `Lemma 2.1`: conjugate order equality, split-CM evenness & regular product sum;
- `Lemma 2.2`: `Sym²` trace identity, Haar second-moment values (`c₂ = 1, 2, 1`), and
  single-quaternion circle-normalizer coset exclusion;
- `Prop 2.3`: finite-group return-cycle trace average, signed rectangle second-difference bound
  & one-prime geometric series sum;
- `Prop 2.4`: four-pair signed-rectangle profile averaging & positive-integer `λ → ∞` upper bound;
- `Section 3.1–3.4` & `Prop 3.1`: finite-group scaled extension and abelian Fourier energy,
  quaternion-to-`M_2(ℂ)` `⋆`-embedding, nonreal character block projection/complex structure,
  compressed-trace fixation, and all four direction/axis extractions (including constructing `S`
  from `C_0` compressed trace in the split-CM matrix case and `S_χ` from `H` compressed trace in
  the character case);
- `Lemma 4.1`: horizontal mark Gram law, quartet pairing, and downward crossing phase shift;
- `Prop 4.2`: quantitative overlap, duration-ratio, and binary-cube covering bounds;
- `Prop 4.3`: finite-sum degree-one place-counting descent (`e = 1`), concrete two-coordinate
  Weierstrass point descent, Frobenius equivariance (`X_{i,a} = a X_{i,1}`) on the exact same
  geometric point family `X`, rational-to-real kernel extension, and Gram-operator injectivity
  (`m_χ ≥ r_χ`, `rk E(B) ≥ r`);
- `Section 5`: Frobenius reciprocity, cyclic squeeze, cyclic-induced span of `ClassFunc G`,
  linear extension without fractional `L`-powers, and arbitrary intermediate field `Y = P^A` transfer.

The structures below (`ArithmeticEquivariantInputs`, `ArithmeticCMInputs`) explicitly record the
unformalized analytic-number-theory & arithmetic-intersection realization bridge depending on
`GoelGRH v6` (Thm 3.1 / §§3.1–3.3), `OAIRH`/`OAIBSD`/`OAISha`, and `Chandler` (§§2–10), together
with the manuscript's extensions of those constructions to `E/F` (deriving `UpperComparisonProfileData`
from `E`'s signed Euler coefficients and constructing `SharedCharPointRealization` /
`SharedFieldPointRealization` from the arithmetic-intersection pencils and placewise return tests;
see `A4_LIMITATION_RECORD.md`). -/

/-- Shared geometric point family bundle for a nonreal character `χ` (`χ² ≠ 1`) of a cyclic
subgroup `H`: ONE SINGLE point family `X : Fin rChi → H → GeomPoint` (inside an ambient
geometric point space `E(K̄) ⊗ ℚ` with Galois action `galAct` and rational-point subspace
`mwSub ≃ MWQ`) is passed through:
1. degree-one place-counting descent (`e = 1 → X i a ∈ mwSub`),
2. Frobenius equivariance (`X i a = galAct a (X i 1)` on the EXACT SAME `X`), and
3. rational-kernel integral relations (`CharRelationData` parameterized by the EXACT descended
   points `mwEquiv.symm ⟨X i a, hmem i a⟩`). -/
structure SharedCharPointRealization {H MWQ : Type*} [Group H] [Fintype H]
    [AddCommGroup MWQ] [Module ℚ MWQ]
    (mwRepQ : Representation ℚ H MWQ) (χ : H →* ℂˣ) (rChi : ℕ) where
  GeomPoint : Type
  [instAddGeom : AddCommGroup GeomPoint]
  [instModGeom : Module ℚ GeomPoint]
  galAct : H →* (GeomPoint →ₗ[ℚ] GeomPoint)
  mwSub : Submodule ℚ GeomPoint
  mwEquiv : MWQ ≃ₗ[ℚ] mwSub
  hmwEquiv_gal : ∀ (a : H) (x : MWQ), (mwEquiv (mwRepQ a x) : GeomPoint) = galAct a (mwEquiv x)
  /-- The SINGLE shared geometric point family `X_{i,a}` constructed from the axes of Prop 3.1(ii). -/
  X : Fin rChi → H → GeomPoint
  /-- Two-coordinate degree-one place-counting descent data (`x`- and `y`-coordinates) tied to
  each `X i a`, matching `concrete_point_descent_from_two_coord_counts`. -/
  descentX : Fin rChi → H → DegreeOneCountingData
  descentY : Fin rChi → H → DegreeOneCountingData
  hdesc_mem : ∀ i a, (descentX i a).e = 1 → (descentY i a).e = 1 → X i a ∈ mwSub
  /-- Frobenius equivariance gap data on the EXACT SAME `X`. -/
  frob : FrobeniusEquivarianceData H rChi GeomPoint (fun a x => galAct a x)
  hfrob_X : frob.X = X
  /-- Rational-kernel integral relation data on the EXACT SAME descended & equivariant `X`. -/
  rel : ∀ (hmem : ∀ i a, X i a ∈ mwSub) (_heq : ∀ i a, X i a = galAct a (X i 1)),
    CharRelationData mwRepQ χ rChi (fun i a => mwEquiv.symm ⟨X i a, hmem i a⟩)

attribute [instance] SharedCharPointRealization.instAddGeom SharedCharPointRealization.instModGeom

/-- Shared geometric point family bundle for a field case (`E(B)` or quadratic twist `E^χ(B)`):
ONE SINGLE point family `X : Fin r → GeomPoint` descends via degree-one place counting
(`e = 1 → X i ∈ mwSub`) and enters `FieldRelationData` parameterized by that EXACT `X`. -/
structure SharedFieldPointRealization (MWQ : Type*) [AddCommGroup MWQ] [Module ℚ MWQ] (r : ℕ) where
  GeomPoint : Type
  [instAddGeom : AddCommGroup GeomPoint]
  [instModGeom : Module ℚ GeomPoint]
  mwSub : Submodule ℚ GeomPoint
  mwEquiv : MWQ ≃ₗ[ℚ] mwSub
  X : Fin r → GeomPoint
  descentX : Fin r → DegreeOneCountingData
  descentY : Fin r → DegreeOneCountingData
  hdesc_mem : ∀ i, (descentX i).e = 1 → (descentY i).e = 1 → X i ∈ mwSub
  rel : ∀ (hmem : ∀ i, X i ∈ mwSub),
    FieldRelationData MWQ r (fun i => mwEquiv.symm ⟨X i, hmem i⟩)

attribute [instance] SharedFieldPointRealization.instAddGeom SharedFieldPointRealization.instModGeom

/-- Complete cyclic-subgroup realization for a nonreal character `χ` (`χ² ≠ 1`) of cyclic `H ≤ G`. -/
structure CyclicNonrealCharInput {H MWQ : Type*} [Group H] [Fintype H]
    [AddCommGroup MWQ] [Module ℚ MWQ]
    (mwRepQ : Representation ℚ H MWQ) (χ : H →* ℂˣ) (rChi : ℕ) where
  h_nonreal : χ * χ ≠ 1
  dirSpace : CharBlockSpace χ rChi
  pointsFromAxes :
    CharDirections χ dirSpace.W dirSpace.leftOps dirSpace.rightOps dirSpace.actH rChi →
    SharedCharPointRealization mwRepQ χ rChi

/-- Complete cyclic-subgroup realization for a real character `χ` (`χ² = 1`) of cyclic `H ≤ G`,
via the quadratic twist `E^χ / B` (`B = P^H`). -/
structure CyclicRealCharInput {H MWQ : Type*} [Group H] [Fintype H]
    [AddCommGroup MWQ] [Module ℚ MWQ]
    (mwRepQ : Representation ℚ H MWQ) (χ : H →* ℂˣ) (rChi : ℕ) where
  h_real : IsRealChar χ
  TwistMWQ : Type
  [instAddTwist : AddCommGroup TwistMWQ]
  [instModTwist : Module ℚ TwistMWQ]
  [instFinTwist : FiniteDimensional ℚ TwistMWQ]
  twist_rk_eq : Module.finrank ℚ TwistMWQ = homDim (charRep χ) (complexifyRep mwRepQ)
  dirSpace : QuatBimoduleSpace rChi
  pointsFromAxes :
    QuatFieldDirections dirSpace.W dirSpace.leftOps dirSpace.rightOps rChi →
    SharedFieldPointRealization TwistMWQ rChi

attribute [instance] CyclicRealCharInput.instAddTwist CyclicRealCharInput.instModTwist
  CyclicRealCharInput.instFinTwist

/-- Abstract equivariant Galois BSD system (used by both concrete arithmetic reductions and
synthetic consistency witnesses):
- `G` finite group, `N ⊴ G` abelian, `MWQ` finite-dim `ℚ`-rep of `G`,
- signed `ℤ`-valued `ordLRep` / `ordL_intermediate` with holomorphy, additivity,
  iso-invariance, and local induction invariance (derived in the concrete arithmetic layer
  from entire twisted `L`-functions via `hasOrderAtOne_unique` and `hasOrderAtOne_mul`),
- four-pair profile upper comparison `upper_P`,
- direction spaces & single-point-family realizations at every cyclic `H ≤ G`
  and every positive-order character `χ : H →* ℂˣ`. -/
structure EquivariantGaloisBSDSystem where
  G : Type
  [instGroupG : Group G]
  [instFintypeG : Fintype G]
  N : Subgroup G
  hN_normal : N.Normal
  hN_abelian : ∀ x ∈ N, ∀ y ∈ N, x * y = y * x
  MWQ : Type
  [instAddMW : AddCommGroup MWQ]
  [instModMW : Module ℚ MWQ]
  [instFinMW : FiniteDimensional ℚ MWQ]
  mwRepQ : Representation ℚ G MWQ
  ordLRep : ∀ {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W],
    Representation ℂ G W → ℤ
  ordL_intermediate : ∀ (A : Subgroup G)
    {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W],
    Representation ℂ A W → ℤ
  ordLRep_iso : ∀ {W₁ W₂ : Type} [AddCommGroup W₁] [Module ℂ W₁] [FiniteDimensional ℂ W₁]
    [AddCommGroup W₂] [Module ℂ W₂] [FiniteDimensional ℂ W₂]
    {ρ₁ : Representation ℂ G W₁} {ρ₂ : Representation ℂ G W₂},
    ρ₁.Equiv ρ₂ → ordLRep ρ₁ = ordLRep ρ₂
  ordLRep_prod : ∀ {W₁ W₂ : Type} [AddCommGroup W₁] [Module ℂ W₁] [FiniteDimensional ℂ W₁]
    [AddCommGroup W₂] [Module ℂ W₂] [FiniteDimensional ℂ W₂]
    (ρ₁ : Representation ℂ G W₁) (ρ₂ : Representation ℂ G W₂),
    ordLRep (ρ₁.prod ρ₂) = ordLRep ρ₁ + ordLRep ρ₂
  ordL_intermediate_eq_ind : ∀ (A : Subgroup G)
    {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ A W),
    ordL_intermediate A ρ = ordLRep (Representation.ind A.subtype ρ)
  ordLRep_nonneg : ∀ {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ G W), 0 ≤ ordLRep ρ
  /-- Four-pair profile upper comparison for `(E, P)`. -/
  upper_P : UpperComparisonProfileData (Module.finrank ℚ MWQ)
    (ordL_intermediate ⊥ (Representation.trivial ℂ (⊥ : Subgroup G) ℂ))
  cyclicRealInput : ∀ (H : Subgroup G) [Fintype H] [IsCyclic H] (χ : H →* ℂˣ),
    IsRealChar χ → 0 < ordL_intermediate H (charRep χ) →
    CyclicRealCharInput (mwRepQ.comp H.subtype) χ
      (ordL_intermediate H (charRep χ)).toNat
  cyclicNonrealInput : ∀ (H : Subgroup G) [Fintype H] [IsCyclic H] (χ : H →* ℂˣ),
    ¬ IsRealChar χ → 0 < ordL_intermediate H (charRep χ) →
    CyclicNonrealCharInput (mwRepQ.comp H.subtype) χ
      (ordL_intermediate H (charRep χ)).toNat

attribute [instance] EquivariantGaloisBSDSystem.instGroupG EquivariantGaloisBSDSystem.instFintypeG
  EquivariantGaloisBSDSystem.instAddMW EquivariantGaloisBSDSystem.instModMW
  EquivariantGaloisBSDSystem.instFinMW

/-- The three CM direction cases for a CM elliptic curve `E/F` over a CM field `F`:
- `nonsplit`: `M ⊄ F` (`d = 4`, full quaternion bimodule on `W_J`),
- `splitCommon`: `M ⊂ F, Δ = 1` (`d = 2`, common entry on `K_0`; evenness of `r` is PROVED from
  `heckeRefl : FunctionalEqOrderData` via Lemma 2.1, NOT assumed!),
- `splitMatrix`: `M ⊂ F, Δ ≠ 1` (`d = 2`, `M_2(ℂ)` block on `K_0`; `S` is CONSTRUCTED from `C_0`
  compressed trace and evenness of `r` is PROVED from `heckeRefl`!). -/
inductive CMFieldDirBranch (MWQ : Type) [AddCommGroup MWQ] [Module ℚ MWQ] (r : ℕ) where
  | nonsplit (dirSpace : QuatBimoduleSpace r)
      (pointsFromAxes :
        QuatFieldDirections dirSpace.W dirSpace.leftOps dirSpace.rightOps r →
        SharedFieldPointRealization MWQ r)
  | splitCommon (heckeRefl : FunctionalEqOrderData)
      (hr_sum : r = heckeRefl.rChi + heckeRefl.rConj)
      (dirSpace : SplitCMCommonEntrySpace r)
      (pointsFromAxes :
        CircleFieldDirections dirSpace.W dirSpace.leftOps dirSpace.R_i r →
        SharedFieldPointRealization MWQ r)
  | splitMatrix (heckeRefl : FunctionalEqOrderData)
      (hr_sum : r = heckeRefl.rChi + heckeRefl.rConj)
      (dirSpace : SplitCMMatrixSpace r)
      (pointsFromAxes :
        MatrixFieldDirections dirSpace.W dirSpace.leftOps
          (realCharStruct (fun c => dirSpace.actC0 c) dirSpace.eta) dirSpace.R_i r →
        SharedFieldPointRealization MWQ r)

/-- Data for a CM elliptic curve `E/F` over a CM field `F` (without assuming descent to `F⁺`). -/
structure CMCurveData where
  MWQ : Type
  [instAdd : AddCommGroup MWQ]
  [instMod : Module ℚ MWQ]
  [instFin : FiniteDimensional ℚ MWQ]
  ordL : ℤ
  hordL_nonneg : 0 ≤ ordL
  upper_F : UpperComparisonProfileData (Module.finrank ℚ MWQ) ordL
  branch : 0 < ordL → CMFieldDirBranch MWQ ordL.toNat

attribute [instance] CMCurveData.instAdd CMCurveData.instMod CMCurveData.instFin

/-- Abstract CM-field BSD system covering both CM curves (all three direction branches + `r = 0`)
and non-CM curves (via the trivial Galois tower `P = R = F`). -/
inductive CMCurveFieldSystem where
  | cmCurve (d : CMCurveData)
  | nonCMCurve (sys : EquivariantGaloisBSDSystem) (hTrivialG : Subsingleton sys.G)

noncomputable def CMCurveFieldSystem.rk : CMCurveFieldSystem → ℕ
  | .cmCurve d => Module.finrank ℚ d.MWQ
  | .nonCMCurve sys _ => Module.finrank ℚ sys.MWQ

def CMCurveFieldSystem.ordL : CMCurveFieldSystem → ℤ
  | .cmCurve d => d.ordL
  | .nonCMCurve sys _ => sys.ordLRep (Representation.trivial ℂ sys.G ℂ)

/-! ### Concrete Arithmetic Realization Interfaces (Connecting Actual `NumberField`,
`WeierstrassCurve`, `HasGeometricCM`, `MordellWeilQ`, `mwGaloisRep`, and Entire Twisted L-Series) -/

/-- Concrete arithmetic realization package for **Theorem 1.2** on an ACTUAL non-CM elliptic curve
`E : WeierstrassCurve F` (`[E.IsElliptic]`, `hNonCM : ¬ HasGeometricCM E`) over an ACTUAL totally
real or CM number field `F` and an ACTUAL finite Galois extension `P/F` with intermediate totally
real or CM Galois `R/F` and abelian `P/R`:
- `G` is LITERALLY `P ≃ₐ[F] P`; `N` is LITERALLY `R.fixingSubgroup`;
- `MWQ` is LITERALLY `MordellWeilQ (E.baseChange P) = ℚ ⊗[ℤ] (E.baseChange P).toAffine.Point`;
- `mwRepQ` is LITERALLY `mwGaloisRep E P` (built from `WeierstrassCurve.Affine.Point.map`);
- EVERY finite-dim complex representation `ρ` of `Gal(P/F)` (and of `Gal(P/Y)` at every intermediate
  field `Y`) has an **ENTIRE analytic function** `Lcont_rep ρ : ℂ → ℂ` (resp.
  `Lcont_intermediate_rep Y ρ : ℂ → ℂ`) continuing the twisted Euler product
  `IsAnalyticContinuationOfTwistedLSeries` with explicit arithmetic-Frobenius good local factors
  `det(I - a_p ρ(Frob_p^{arith}) T + q_p ρ(Frob_p^{arith})² T²)` (and constant term `1` checked
  locally at bad/ramified primes, with the full inertia-invariant factors supplied by `GoelGRH v6 §3.2`);
- At trivial `ρ` over every `Y`, `Lcont_intermediate_rep Y trivial` continues Mathlib's genuine
  `(E.baseChange Y).LSeries` (including bad factors), pinning the order uniquely via
  `analyticContinuation_ordAtOne_unique`;
- All order laws (`ordLRep_iso`, `ordLRep_prod`, `ordLRep_nonneg`, `ordL_intermediate_eq_ind`)
  are **DERIVED** from the function-level identities on `ℂ` via `hasOrderAtOne_unique` and
  `hasOrderAtOne_mul`! -/
structure ArithmeticEquivariantInputs
    (F P : Type) [Field F] [NumberField F] [DecidableEq F]
    [Field P] [NumberField P] [DecidableEq P]
    [Algebra F P] [IsGalois F P]
    (hF : IsTotallyRealOrCM F)
    (R : IntermediateField F P) (hR : IsTotallyRealOrCM R)
    (hR_gal : IsGalois F R)
    (hPR_ab : ∀ x ∈ R.fixingSubgroup, ∀ y ∈ R.fixingSubgroup, x * y = y * x)
    (E : WeierstrassCurve F) [E.IsElliptic]
    (hNonCM : ¬ HasGeometricCM E)
    [FiniteDimensional ℚ (MordellWeilQ (E.baseChange P))] where
  /-- Entire twisted L-function `L(E/F, ρ, s)` for every finite-dim complex rep `ρ` of `Gal(P/F)`. -/
  Lcont_rep : ∀ {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W],
    Representation ℂ (P ≃ₐ[F] P) W → ℂ → ℂ
  /-- Exact vanishing order `ord_{s=1} L(E/F, ρ, s)` uniquely determined by `Lcont_rep ρ`. -/
  ordLRep : ∀ {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W],
    Representation ℂ (P ≃ₐ[F] P) W → ℤ
  /-- `Lcont_rep ρ` is entire and continues the twisted Euler product with arithmetic-Frobenius
  good factors `twistedGoodLocalPoly`; at bad/ramified primes Lean checks constant term `1`
  locally while `GoelGRH v6 Thm 3.1 / §3.2` supplies the inertia-invariant local factors. -/
  hLcont_rep : ∀ {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ (P ≃ₐ[F] P) W),
    IsAnalyticContinuationOfTwistedLSeries E ρ (Lcont_rep ρ) (ordLRep ρ)
  /-- Entire twisted L-function `L(E/Y, ρ, s)` at every intermediate field `Y` and rep `ρ` of `Gal(P/Y)`. -/
  Lcont_intermediate_rep : ∀ (Y : IntermediateField F P)
    {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W],
    Representation ℂ (P ≃ₐ[Y] P) W → ℂ → ℂ
  /-- Exact vanishing order `ord_{s=1} L(E/Y, ρ, s)` uniquely determined by `Lcont_intermediate_rep Y ρ`. -/
  ordL_intermediate : ∀ (Y : IntermediateField F P)
    {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W],
    Representation ℂ (P ≃ₐ[Y] P) W → ℤ
  /-- `Lcont_intermediate_rep Y ρ` is entire and continues the twisted Euler product of `E/Y`. -/
  hLcont_intermediate_rep : ∀ (Y : IntermediateField F P)
    {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ (P ≃ₐ[Y] P) W),
    IsAnalyticContinuationOfTwistedLSeries (E.baseChange Y) ρ
      (Lcont_intermediate_rep Y ρ) (ordL_intermediate Y ρ)
  /-- At trivial `ρ` over every intermediate field `Y`, `Lcont_intermediate_rep Y trivial` matches
  Mathlib's genuine `(E.baseChange Y).LSeries` (including bad Euler factors) on `{Re s > 3/2}`. -/
  hLcont_intermediate_triv : ∀ Y : IntermediateField F P,
    IsAnalyticContinuationOfLSeries (E.baseChange Y)
      (Lcont_intermediate_rep Y (Representation.trivial ℂ (P ≃ₐ[Y] P) ℂ))
      (ordL_intermediate Y (Representation.trivial ℂ (P ≃ₐ[Y] P) ℂ))
  /-- Function-level isomorphism invariance on all of `ℂ`. -/
  Lcont_rep_iso : ∀ {W₁ W₂ : Type} [AddCommGroup W₁] [Module ℂ W₁] [FiniteDimensional ℂ W₁]
    [AddCommGroup W₂] [Module ℂ W₂] [FiniteDimensional ℂ W₂]
    {ρ₁ : Representation ℂ (P ≃ₐ[F] P) W₁} {ρ₂ : Representation ℂ (P ≃ₐ[F] P) W₂},
    ρ₁.Equiv ρ₂ → Lcont_rep ρ₁ = Lcont_rep ρ₂
  /-- Function-level direct-sum product `L(E/F, ρ₁ ⊕ ρ₂, s) = L(E/F, ρ₁, s) L(E/F, ρ₂, s)` on `ℂ`. -/
  Lcont_rep_prod : ∀ {W₁ W₂ : Type} [AddCommGroup W₁] [Module ℂ W₁] [FiniteDimensional ℂ W₁]
    [AddCommGroup W₂] [Module ℂ W₂] [FiniteDimensional ℂ W₂]
    (ρ₁ : Representation ℂ (P ≃ₐ[F] P) W₁) (ρ₂ : Representation ℂ (P ≃ₐ[F] P) W₂) (s : ℂ),
    Lcont_rep (ρ₁.prod ρ₂) s = Lcont_rep ρ₁ s * Lcont_rep ρ₂ s
  /-- Function-level local induction invariance `L(E/Y, ρ, s) = L(E/F, Ind_{Gal(P/Y)}^{Gal(P/F)} ρ, s)`
  on all of `ℂ` (`GoelGRH v6 §3.2` + `Lemma 2.1`, including ramified inertia-invariant factors). -/
  Lcont_intermediate_eq_ind : ∀ (Y : IntermediateField F P)
    {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ (P ≃ₐ[Y] P) W) (s : ℂ),
    Lcont_intermediate_rep Y ρ s =
      Lcont_rep (Representation.ind Y.fixingSubgroup.subtype
        (ρ.comp Y.fixingSubgroupEquiv.toMonoidHom)) s
  /-- Four-pair profile upper comparison for `(E.baseChange P, P)` (packaging the unformalized
  derivation of `T(x)` and the Chandler §6.8 + Prop 2.3–2.4 finite gain bound from `E`'s Euler
  coefficients and `OAIRH`/`OAIBSD`). -/
  upper_P : UpperComparisonProfileData (mordellWeilRank (E.baseChange P))
    (ordL_intermediate ⊤ (Representation.trivial ℂ (P ≃ₐ[(⊤ : IntermediateField F P)] P) ℂ))
  /-- For every cyclic subgroup `H ≤ Gal(P/F)` (corresponding to `B = P^H`) and every
  positive-order character `χ : H →* ℂˣ`, the direction-space and single-point-family
  realizations on the ACTUAL `mwGaloisRep E P` (packaging the unformalized `OAIRH`/`OAIBSD`/
  `Chandler §§7–10` + Prop 4.2 placewise arithmetic-intersection construction). -/
  cyclicRealInput : ∀ (H : Subgroup (P ≃ₐ[F] P)) [Fintype H] [IsCyclic H] (χ : H →* ℂˣ),
    IsRealChar χ → 0 < ordLRep (Representation.ind H.subtype (charRep χ)) →
    CyclicRealCharInput ((mwGaloisRep (P := P) E).comp H.subtype) χ
      (ordLRep (Representation.ind H.subtype (charRep χ))).toNat
  cyclicNonrealInput : ∀ (H : Subgroup (P ≃ₐ[F] P)) [Fintype H] [IsCyclic H] (χ : H →* ℂˣ),
    ¬ IsRealChar χ → 0 < ordLRep (Representation.ind H.subtype (charRep χ)) →
    CyclicNonrealCharInput ((mwGaloisRep (P := P) E).comp H.subtype) χ
      (ordLRep (Representation.ind H.subtype (charRep χ))).toNat

/-- Concrete arithmetic realization package for **Theorem 1.1** on an ACTUAL elliptic curve
`E : WeierstrassCurve F` (`[E.IsElliptic]`) over an ACTUAL CM number field `F` (`IsCMField F`),
with NO descent hypothesis to `F⁺`:
- `Lcont_E` is an ENTIRE analytic continuation of Mathlib's genuine `E.LSeries` with uniquely
  determined order `ordL_E` at `1` (`analyticContinuation_ordAtOne_unique`);
- Case selection is canonically linked to `HasGeometricCM E`:
  - if `HasGeometricCM E`, supplies the CM upper profile + three-branch direction/point realization;
  - if `¬ HasGeometricCM E`, supplies `ArithmeticEquivariantInputs` at the trivial Galois tower
    `P = R = F` (where `¬ HasGeometricCM E` is explicitly discharged!). -/
structure ArithmeticCMInputs
    (F : Type) [Field F] [NumberField F] [DecidableEq F] (hCM : IsCMField F)
    (E : WeierstrassCurve F) [E.IsElliptic]
    [FiniteDimensional ℚ (MordellWeilQ E)]
    [FiniteDimensional ℚ (MordellWeilQ (E.baseChange F))] where
  Lcont_E : ℂ → ℂ
  ordL_E : ℤ
  hLcont_E : IsAnalyticContinuationOfLSeries E Lcont_E ordL_E
  /-- CM branch (triggered when `HasGeometricCM E`): upper profile + all 3 direction branches. -/
  cmCase : HasGeometricCM E →
    UpperComparisonProfileData (mordellWeilRank E) ordL_E ×
      (0 < ordL_E → CMFieldDirBranch (MordellWeilQ E) ordL_E.toNat)
  /-- Non-CM branch (triggered when `¬ HasGeometricCM E`): Theorem 1.2 at the trivial tower
  `P = R = F`, with `H.ordLRep trivial = ordL_E`. -/
  nonCMCase : (hNonCM : ¬ HasGeometricCM E) →
    { H : ArithmeticEquivariantInputs F F (Or.inr hCM) ⊤
        (Or.inr (isCMField_top_self hCM))
        isGalois_top_self
        (fun x _ y _ => by
          have hx : x = 1 := Subsingleton.elim x 1
          have hy : y = 1 := Subsingleton.elim y 1
          simp [hx, hy])
        E hNonCM //
      H.ordLRep (Representation.trivial ℂ (F ≃ₐ[F] F) ℂ) = ordL_E }

end BSDRankCM
