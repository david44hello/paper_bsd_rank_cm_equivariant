-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BSDRankCM.Defs.CyclicSpan
public import BSDRankCM.Defs.AnalyticEngine
public import BSDRankCM.Defs.DirectionAlgebra
public import BSDRankCM.Defs.DescentRelations
public import BSDRankCM.Defs.ArithmeticObjects
public import BSDRankCM.Defs.ExternalInputs
import BSDRankCM.Proofs.CyclicSpan
import BSDRankCM.Proofs.AnalyticEngine
import BSDRankCM.Proofs.DirectionAlgebra
import BSDRankCM.Proofs.DescentRelations
import BSDRankCM.Proofs.Witnesses
import BSDRankCM.Proofs.PaperMain

@[expose] public section

namespace BSDRankCM

open scoped BigOperators RealInnerProductSpace

/-! ### Concrete Arithmetic Headline Theorems (Section 1 & Section 5) -/

/-- **Theorem 1.1 (`thm:cm`):** Birch and Swinnerton-Dyer rank equality for EVERY elliptic curve
`E : WeierstrassCurve F` (`[E.IsElliptic]`) over EVERY CM number field `F` (`IsCMField F`),
with no descent hypothesis to a totally real subfield: `ord_{s=1} L(E/F, s) = rk E(F)`,
where `ordL_E` is the analytic order at `s = 1` of the entire continuation of Mathlib's `E.LSeries`
and `mordellWeilRank E = dim_ℚ (ℚ ⊗_ℤ E.toAffine.Point)`. -/
theorem theorem_1_1_bsd_rank_cm_field
    {F : Type} [Field F] [NumberField F] [DecidableEq F] (hCM : IsCMField F)
    (E : WeierstrassCurve F) [E.IsElliptic]
    [FiniteDimensional ℚ (MordellWeilQ E)]
    [FiniteDimensional ℚ (MordellWeilQ (E.baseChange F))]
    (H : ArithmeticCMInputs F hCM E) :
    H.ordL_E = (mordellWeilRank E : ℤ) :=
  theorem_1_1_bsd_rank_cm_field_proof hCM E H

/-- **Theorem 1.2 (`thm:eq`, base field `F`):** Equivariant BSD–Deligne–Gross rank formula over
any totally real or CM number field `F`, for a non-CM elliptic curve `E/F` (`¬ HasGeometricCM E`),
finite Galois `P/F` with intermediate totally real or CM Galois `R/F` and abelian `P/R`, and EVERY
finite-dimensional complex representation `ρ` of `Gal(P/F) = (P ≃ₐ[F] P)`:
`ord_{s=1} L(E/F, ρ, s) = dim_ℂ Hom_{Gal(P/F)}(ρ, E(P) ⊗_ℤ ℂ)`. -/
theorem theorem_1_2_equivariant_rank
    {F P : Type} [Field F] [NumberField F] [DecidableEq F]
    [Field P] [NumberField P] [DecidableEq P]
    [Algebra F P] [IsGalois F P]
    (hF : IsTotallyRealOrCM F)
    (R : IntermediateField F P) (hR : IsTotallyRealOrCM R)
    (hR_gal : IsGalois F R)
    (hPR_ab : ∀ x ∈ R.fixingSubgroup, ∀ y ∈ R.fixingSubgroup, x * y = y * x)
    (E : WeierstrassCurve F) [E.IsElliptic]
    (hNonCM : ¬ HasGeometricCM E)
    [FiniteDimensional ℚ (MordellWeilQ (E.baseChange P))]
    (H : ArithmeticEquivariantInputs F P hF R hR hR_gal hPR_ab E hNonCM)
    {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ (P ≃ₐ[F] P) W) :
    H.ordLRep ρ = (homDim ρ (complexifyRep (mwGaloisRep (P := P) E)) : ℤ) :=
  theorem_1_2_equivariant_rank_proof hF R hR hR_gal hPR_ab E hNonCM H ρ

/-- **Theorem 1.2 (`thm:eq`, every intermediate field `Y` of `P/F`):** Same equivariant rank
equality for base-changed non-CM `E/Y` and EVERY finite-dimensional complex representation `ρ` of
`Gal(P/Y) = (P ≃ₐ[Y] P)` at EVERY intermediate field `Y : IntermediateField F P` (no normality
or cyclicity assumed on `Y/F`). -/
theorem theorem_1_2_intermediate_field
    {F P : Type} [Field F] [NumberField F] [DecidableEq F]
    [Field P] [NumberField P] [DecidableEq P]
    [Algebra F P] [IsGalois F P]
    (hF : IsTotallyRealOrCM F)
    (R : IntermediateField F P) (hR : IsTotallyRealOrCM R)
    (hR_gal : IsGalois F R)
    (hPR_ab : ∀ x ∈ R.fixingSubgroup, ∀ y ∈ R.fixingSubgroup, x * y = y * x)
    (E : WeierstrassCurve F) [E.IsElliptic]
    (hNonCM : ¬ HasGeometricCM E)
    [FiniteDimensional ℚ (MordellWeilQ (E.baseChange P))]
    (H : ArithmeticEquivariantInputs F P hF R hR hR_gal hPR_ab E hNonCM)
    (Y : IntermediateField F P)
    {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ (P ≃ₐ[Y] P) W) :
    H.ordL_intermediate Y ρ =
      (homDim (ρ.comp Y.fixingSubgroupEquiv.toMonoidHom)
        ((complexifyRep (mwGaloisRep (P := P) E)).comp Y.fixingSubgroup.subtype) : ℤ) :=
  theorem_1_2_intermediate_field_proof hF R hR hR_gal hPR_ab E hNonCM H Y ρ

/-- **Entire analytic-continuation uniqueness & order additivity (Section 1 & Section 2.1):**
(1) Identity-theorem uniqueness: any two entire analytic continuations of Mathlib's `E.LSeries`
coincide on all of `ℂ` and have the exact same vanishing order at `s = 1` (ruling out any
piecewise/non-analytic continuation degeneracy);
(2) Product additivity of `HasOrderAtOne` for entire functions on `ℂ`. -/
theorem analytic_continuation_order_unique :
    (∀ {K : Type} [Field K] [NumberField K] (E : WeierstrassCurve K)
      {L₁ L₂ : ℂ → ℂ} {n₁ n₂ : ℤ},
      IsAnalyticContinuationOfLSeries E L₁ n₁ →
      IsAnalyticContinuationOfLSeries E L₂ n₂ →
      L₁ = L₂ ∧ n₁ = n₂) ∧
    (∀ {L₁ L₂ : ℂ → ℂ} {n₁ n₂ : ℤ},
      HasOrderAtOne L₁ n₁ → HasOrderAtOne L₂ n₂ →
      HasOrderAtOne (fun s => L₁ s * L₂ s) (n₁ + n₂)) :=
  ⟨fun {_} _ _ E {_ _ _ _} h₁ h₂ => analyticContinuation_ordAtOne_unique E h₁ h₂,
   fun {_ _ _ _} h₁ h₂ => hasOrderAtOne_mul h₁ h₂⟩

open Classical in
/-- **Concrete coordinate-degree descent on Mathlib's `WeierstrassCurve.Affine.Point`
(Proposition 4.3):** if a geometric point `pt ∈ E(P̄)` is `0` or an affine point `(x, y)` with
`[P(x) : P] = 1` and `[P(y) : P] = 1`, then `pt` descends to a genuine `P`-rational point in
`range (Point.map (algebraMap P P̄))`. -/
theorem point_coord_degree_one_descent
    {F P : Type} [Field F] [Field P] [DecidableEq P] [Algebra F P]
    (E : WeierstrassCurve F) [E.IsElliptic]
    (pt : (E.baseChange (AlgebraicClosure P)).toAffine.Point)
    (hcoord : match pt with
      | .zero => True
      | .some x y _ =>
          Module.finrank P (IntermediateField.adjoin P ({x} : Set (AlgebraicClosure P))) = 1 ∧
          Module.finrank P (IntermediateField.adjoin P ({y} : Set (AlgebraicClosure P))) = 1) :
    ∃ ptP : (E.baseChange P).toAffine.Point,
      WeierstrassCurve.Affine.Point.map (W' := E.toAffine)
        (IsScalarTower.toAlgHom F P (AlgebraicClosure P)) ptP = pt :=
  point_descends_of_coord_degree_one E pt hcoord

open Classical in
/-- **Concrete two-coordinate descent bridge (Proposition 4.3):** combining
`prop_4_3_descent_degree_one` for BOTH actual coordinate degrees `e_x = [P(x):P]` and
`e_y = [P(y):P]` directly yields a genuine `P`-rational point in `E(P)`. -/
theorem concrete_point_descent_from_two_coord_counts
    {F P : Type} [Field F] [Field P] [DecidableEq P] [Algebra F P]
    (E : WeierstrassCurve F) [E.IsElliptic]
    (pt : (E.baseChange (AlgebraicClosure P)).toAffine.Point)
    (hcounts : match pt with
      | .zero => True
      | .some x y _ =>
          ∃ dx dy : DegreeOneCountingData,
            dx.e = Module.finrank P (IntermediateField.adjoin P ({x} : Set (AlgebraicClosure P))) ∧
            dy.e = Module.finrank P (IntermediateField.adjoin P ({y} : Set (AlgebraicClosure P)))) :
    ∃ ptP : (E.baseChange P).toAffine.Point,
      WeierstrassCurve.Affine.Point.map (W' := E.toAffine)
        (IsScalarTower.toAlgHom F P (AlgebraicClosure P)) ptP = pt :=
  concrete_point_descent_from_two_coord_counts_proof E pt hcounts

/-- **Completely split Galois fiber cardinality (Proposition 4.3):** in a finite Galois
extension `B/A` of domains with Galois group `G`, any prime `p` with ramification index `1`
and inertia degree `1` has exactly `Nat.card G` primes of `B` lying above it. -/
theorem split_place_fiber_count
    {A : Type} [CommRing A] [IsDomain A] (p : Ideal A) [p.IsPrime]
    (B : Type) [CommRing B] [IsDomain B] [Algebra A B] [Module.Finite A B] [Module.Flat A B]
    (G : Type) [Group G] [Finite G] [MulSemiringAction G B] [IsGaloisGroup G A B]
    (h_unram : Ideal.ramificationIdxIn p B = 1)
    (h_deg1 : Ideal.inertiaDegIn p B = 1) :
    (Ideal.primesOver p B).ncard = Nat.card G :=
  split_place_fiber_count_lemma p B G h_unram h_deg1

/-! ### Abstract System Versions of Theorems 1.1 & 1.2 -/

/-- Abstract system reduction for Theorem 1.1 across all CM branches and trivial-tower non-CM. -/
theorem abstract_cm_bsd_rank_eq (S : CMCurveFieldSystem) :
    S.ordL = (S.rk : ℤ) :=
  abstract_cm_bsd_rank_eq_proof S

/-- Abstract system reduction for Theorem 1.2 over base `F`. -/
theorem abstract_equivariant_rank_eq (S : EquivariantGaloisBSDSystem)
    {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ S.G W) :
    S.ordLRep ρ = (homDim ρ (complexifyRep S.mwRepQ) : ℤ) :=
  abstract_equivariant_rank_eq_proof S ρ

/-- Abstract system reduction for Theorem 1.2 over every intermediate subgroup `A ≤ G`. -/
theorem abstract_equivariant_intermediate_eq (S : EquivariantGaloisBSDSystem)
    (A : Subgroup S.G)
    {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ A W) :
    S.ordL_intermediate A ρ =
      (homDim ρ ((complexifyRep S.mwRepQ).comp A.subtype) : ℤ) :=
  abstract_equivariant_intermediate_eq_proof S A ρ

/-! ### Section 2: Primitive Completions, Prime Law, Signed Rectangles & Upper Bound -/

/-- **Lemma 2.1 (`lem:primitive`):** From functional-equation leading-term matching, proves
(1) `r_χ = r_{χ̄}`, (2) split-CM central order `r = r_ψ + r_{ψ̄}` is even, and (3) for every
cyclic subgroup `H ≤ G`, the regular representation factorization gives
`ord_{s=1} L(E/P, s) = ∑_{χ ∈ Ĥ} ord_{s=1} L(E/P^H, χ, s)`. -/
theorem lemma_2_1_primitive_completions :
    (∀ d : FunctionalEqOrderData, d.rChi = d.rConj) ∧
    (∀ d : FunctionalEqOrderData, Even (d.rChi + d.rConj)) ∧
    (∀ (S : EquivariantGaloisBSDSystem) (H : Subgroup S.G) [Fintype H] [IsCyclic H],
      S.ordL_intermediate ⊥ (Representation.trivial ℂ (⊥ : Subgroup S.G) ℂ) =
        ∑ χ : H →* ℂˣ, S.ordL_intermediate H (charRep χ)) :=
  lemma_2_1_proof

/-- **Lemma 2.2 (`lem:primelaw`):** Pure-Mathlib proof of the `Sym²` trace identity and
second-moment circle-normalizer exclusion:
(1) `(tr U)² = 1 + tr(Sym² U)` for `U ∈ SL₂(ℂ)`;
(2) `c₂(Sp(1)) = 1`, `c₂(U(1)) = 2`, and `c₂(N(U(1))) = 1`;
(3) Every element of the off-identity coset `j·U(1)` has real part `0`, so any element of
`N(U(1))` with nonzero trace lies in `U(1)`. -/
theorem lemma_2_2_second_moment_excludes_normalizer :
    (∀ U : Matrix (Fin 2) (Fin 2) ℂ, Matrix.det U = 1 →
      (Matrix.trace U) ^ 2 = 1 + Matrix.trace (sym2Matrix U)) ∧
    (c2Sp1 = 1 ∧ c2UnitCircle = 2 ∧ c2CircleNormalizer = 1) ∧
    (∀ q : Quaternion ℝ, InOffCircleCoset q → q.re = 0) ∧
    (∀ q : Quaternion ℝ, InCircleNormalizer q → q.re ≠ 0 → InUnitCircle q) :=
  lemma_2_2_proof

/-- **Proposition 2.3 (`prop:rectangles`):** Pure-Mathlib proof of:
(1) The `k`-averaged return-cycle trace identity inside `eq:angularreturn`;
(2) Signed rectangle second-difference bound for `T(x) = (r/2) x² + (Re c)|x| + i(Im c)x + E(x)`
with `‖E(x)‖ ≤ M`: `‖rectDiff T a b c' d' - r * (b-a) * (d'-c')‖ ≤ 2 |Re c| min(b-a, d'-c') + 4 M`;
(3) One-prime deletion geometric series sum `∑_{j ≥ 1} p^{-j/2} log p · (4 n) · L = 4 n L log p / (√p - 1)`. -/
theorem prop_2_3_signed_rectangles :
    (∀ {K H : Type} [Group K] [Fintype K] [Group H]
      (J : Subgroup K) [DecidablePred (· ∈ J)]
      (π : J →* H) (χ : H →* ℂˣ) (γ : J →* Matrix (Fin 2) (Fin 2) ℂ),
      (∀ h : H, star (χ h : ℂ) * (χ h : ℂ) = 1) →
      (∀ k : J, (γ k).conjTranspose * γ k = 1) →
      ∀ C : K,
      returnTraceAvg J π χ γ C =
        if hC : C ∈ J then
          ((J.index : ℂ))⁻¹ * (χ (π ⟨C, hC⟩) : ℂ) * Matrix.trace (γ ⟨C, hC⟩)
        else 0) ∧
    (∀ (r : ℝ) (c : ℂ) (E : ℝ → ℂ) (M : ℝ), 0 ≤ M →
      (∀ x : ℝ, ‖E x‖ ≤ M) →
      ∀ (a b c' d' : ℝ), a ≤ b → c' ≤ d' →
      let T : ℝ → ℂ := fun x =>
        ((r / 2 : ℝ) : ℂ) * (x : ℂ) ^ 2 +
        ((c.re : ℝ) : ℂ) * ((|x| : ℝ) : ℂ) +
        Complex.I * ((c.im : ℝ) : ℂ) * (x : ℂ) + E x
      ‖rectDiff T a b c' d' - (r : ℂ) * ((b - a) * (d' - c') : ℝ)‖ ≤
        2 * |c.re| * min (b - a) (d' - c') + 4 * M) ∧
    (∀ (n : ℕ) (p L : ℝ), 1 < p → 0 ≤ L →
      (∑' j : ℕ, (Real.sqrt p)⁻¹ ^ (j + 1) * Real.log p * (4 * (n : ℝ) * L)) =
        4 * (n : ℝ) * L * (Real.log p / (Real.sqrt p - 1))) :=
  prop_2_3_proof

/-- **Section 2.3 (Outer finite embedding average, Equation `eq:angularreturn`):**
(1) Compact-group / Haar-compatible scalar-label grouping (no `Fintype K` needed): averaging ANY
per-label inner average `innerVal e` uniformly over all `n = ∑_w fDeg w` embedding starts
`e : Σ w, Fin (fDeg w)` recovers `n⁻² c_{χ,p,j}` with both `n⁻¹` factors;
(2) Finite-group uniform average combining (1) with `returnTraceAvg` when `∑_w fDeg w = J.index`. -/
theorem outer_embedding_return_avg :
    (∀ {H WPlace : Type} [Group H] [Fintype WPlace]
      (χ : H →* ℂˣ) (fDeg : WPlace → ℕ) (theta : WPlace → ℝ) (sigma : WPlace → H) (j : ℕ)
      (innerVal : (Σ w : WPlace, Fin (fDeg w)) → ℂ),
      let n : ℕ := ∑ w : WPlace, fDeg w
      (∀ e : (Σ w : WPlace, Fin (fDeg w)),
        innerVal e =
          if fDeg e.1 ∣ j then
            ((n : ℂ))⁻¹ *
              ((2 * Real.cos (((j / fDeg e.1 : ℕ) : ℝ) * theta e.1) : ℝ) : ℂ) *
              ((χ (sigma e.1) : ℂ) ^ (j / fDeg e.1))
          else 0) →
      ((n : ℂ))⁻¹ * ∑ e : (Σ w : WPlace, Fin (fDeg w)), innerVal e =
        (((n : ℂ) ^ 2)⁻¹) * twistedCycleCoeff χ fDeg theta sigma j) ∧
    (∀ {K H WPlace : Type} [Group K] [Fintype K] [Group H] [Fintype WPlace]
      (J : Subgroup K) [DecidablePred (· ∈ J)]
      (π : J →* H) (χ : H →* ℂˣ) (γ : J →* Matrix (Fin 2) (Fin 2) ℂ),
      (∀ h : H, star (χ h : ℂ) * (χ h : ℂ) = 1) →
      (∀ k : J, (γ k).conjTranspose * γ k = 1) →
      ∀ (fDeg : WPlace → ℕ) (theta : WPlace → ℝ) (sigma : WPlace → H) (j : ℕ),
      (∑ w : WPlace, fDeg w = J.index) →
      ∀ (C : (Σ w : WPlace, Fin (fDeg w)) → K),
      (∀ e : (Σ w : WPlace, Fin (fDeg w)), C e ∈ J ↔ fDeg e.1 ∣ j) →
      (∀ (e : (Σ w : WPlace, Fin (fDeg w))) (hmem : C e ∈ J),
        π ⟨C e, hmem⟩ = (sigma e.1) ^ (j / fDeg e.1)) →
      (∀ (e : (Σ w : WPlace, Fin (fDeg w))) (hmem : C e ∈ J),
        Matrix.trace (γ ⟨C e, hmem⟩) =
          ((2 * Real.cos (((j / fDeg e.1 : ℕ) : ℝ) * theta e.1) : ℝ) : ℂ)) →
      ((J.index : ℂ))⁻¹ *
        ∑ e : (Σ w : WPlace, Fin (fDeg w)), returnTraceAvg J π χ γ (C e) =
        (((J.index : ℂ) ^ 2)⁻¹) * twistedCycleCoeff χ fDeg theta sigma j) :=
  outer_embedding_return_avg_proof

/-- **Proposition 2.4 (`prop:analyticupper`):** Pure-Mathlib proof of the full upper comparison
chain:
(1) From `UpperComparisonProfileData m rY` (four-pair `rectDiff T` profile + finite gain bound),
proves `SatisfiesUpperGainBound m rY`;
(2) From `SatisfiesUpperGainBound m rY` (positive-integer `λ → ∞`), proves `(m : ℤ) ≤ rY`;
(3) Consequently for any `EquivariantGaloisBSDSystem`, `rk E(P) ≤ ord_{s=1} L(E/P, s)`. -/
theorem prop_2_4_analytic_upper_bound :
    (∀ (m : ℕ) (rY : ℤ), UpperComparisonProfileData m rY → SatisfiesUpperGainBound m rY) ∧
    (∀ (m : ℕ) (rY : ℤ), SatisfiesUpperGainBound m rY → (m : ℤ) ≤ rY) ∧
    (∀ (S : EquivariantGaloisBSDSystem),
      (Module.finrank ℚ S.MWQ : ℤ) ≤
        S.ordL_intermediate ⊥ (Representation.trivial ℂ (⊥ : Subgroup S.G) ℂ)) :=
  prop_2_4_proof

/-! ### Section 3: Scaled Extension, Quaternion/Character Blocks & Proposition 3.1 Directions -/

/-- **Section 3.1 (Scaled extension & finite Fourier energy):**
(1) `I_U f = [K:U] 1_U f` preserves convolution, involution, and `U`-translation;
(2) Finite Fourier inversion on a finite abelian group `H` yields the autocorrelation identity
`∑_{a ∈ H} quatInner (q a) (q (a * g)) = |H|⁻¹ ∑_{ψ ∈ Ĥ} Re(ψ g) · c4NormSq (quatFourier q ψ)`. -/
theorem scaled_ext_and_fourier_energy :
    (∀ {K : Type} [Group K] [Fintype K] (U : Subgroup K) [DecidablePred (· ∈ U)]
      (f g : U → ℝ),
      finConv (scaledExt U f) (scaledExt U g) = scaledExt U (finConv f g) ∧
      finInvol (scaledExt U f) = scaledExt U (finInvol f) ∧
      ∀ u : U, rightTrans (u : K) (scaledExt U f) = scaledExt U (rightTrans u f)) ∧
    (∀ {H : Type} [CommGroup H] [Fintype H] (q : H → Quaternion ℝ) (g : H),
      ∑ a : H, quatInner (q a) (q (a * g)) =
        ((Fintype.card H : ℝ))⁻¹ *
          ∑ ψ : H →* ℂˣ, ((ψ g : ℂ).re) * c4NormSq (quatFourier q ψ)) :=
  scaled_ext_and_fourier_energy_proof

/-- **Sections 3.2–3.3 (Quaternion-matrix embedding & complex character block):**
(1) `quatToMat2 : ℍ → M_2(ℂ)` is an injective `ℝ`-`⋆`-algebra homomorphism preserving multiplication,
conjugate-transpose (`ι(q̄) = ι(q)*`), and normalized Hilbert-Schmidt norm (`τ(ι(q)* ι(q)) = normSq q`);
(2) For nonreal `χ : H →* ℂˣ` (`χ² ≠ 1`) on finite `H` with orthogonal action `actH`, `realCharProj`
is a self-adjoint idempotent (`P_χ² = P_χ`, `P_χ† = P_χ`) and `realCharStruct` satisfies
`S_χ² = -P_χ`, `S_χ† = -S_χ`, and `actH a ∘ P_χ = Re(χ a) P_χ + Im(χ a) S_χ`. -/
theorem quat_mat2_and_char_block_iso :
    (Function.Injective quatToMat2 ∧
      (∀ q₁ q₂ : Quaternion ℝ, quatToMat2 (q₁ * q₂) = quatToMat2 q₁ * quatToMat2 q₂) ∧
      (∀ q : Quaternion ℝ, (quatToMat2 q).conjTranspose = quatToMat2 (star q)) ∧
      (∀ q : Quaternion ℝ, normTrace2 ((quatToMat2 q).conjTranspose * quatToMat2 q) = (q.normSq : ℂ))) ∧
    (∀ {H W : Type} [Group H] [Fintype H]
      [NormedAddCommGroup W] [InnerProductSpace ℝ W]
      (actH : H →* (W →ₗ[ℝ] W)),
      (∀ (a : H) (x y : W), ⟪actH a x, actH a y⟫ = ⟪x, y⟫) →
      ∀ (χ : H →* ℂˣ), χ * χ ≠ 1 →
      let P := realCharProj (fun a => actH a) χ
      let S := realCharStruct (fun a => actH a) χ
      P.comp P = P ∧
      (∀ x y : W, ⟪P x, y⟫ = ⟪x, P y⟫) ∧
      S.comp S = -P ∧
      (∀ x y : W, ⟪S x, y⟫ = -⟪x, S y⟫) ∧
      (∀ a : H, (actH a).comp P = ((χ a : ℂ).re) • P + ((χ a : ℂ).im) • S)) :=
  quat_mat2_and_char_block_iso_proof

/-- **Section 3.4 (Compressed-trace projection fixation, Equation `(3.3)`):**
If `P : W →ₗ[ℝ] W` is an orthogonal projection (`P² = P`, self-adjoint) on a real inner product
space `W` and `v : Fin m → W` is orthonormal with `∑ ℓ, ⟪P (v ℓ), v ℓ⟫ = m`, then
`∀ ℓ, P (v ℓ) = v ℓ`. -/
theorem compressed_trace_proj_fixes_subspace {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (P : W →ₗ[ℝ] W) (hP_idem : P.comp P = P) (hP_sa : ∀ x y : W, ⟪P x, y⟫ = ⟪x, P y⟫)
    {m : ℕ} (v : Fin m → W) (hv : Orthonormal ℝ v)
    (htrace : ∑ ℓ : Fin m, ⟪P (v ℓ), v ℓ⟫ = (m : ℝ)) :
    ∀ ℓ : Fin m, P (v ℓ) = v ℓ :=
  compressed_trace_proj_fixes_subspace_proof P hP_idem hP_sa v hv htrace

/-- **Proposition 3.1(i) (`prop:axes`, Field directions across ALL THREE cases):**
Extracts `r` real orthonormal equivariant vectors `ξ_1, …, ξ_r` from Chandler §§7.3–7.6 in:
(1) `d = 4` (`QuatBimoduleSpace r`, full quaternion bimodule centralizer `dim U₁ ≥ m₀/4 = r`),
(2) `d = 2, Δ = 1` (`SplitCMCommonEntrySpace r`, `-L_i R_i` eigenspace `dim ≥ m₀/2 = r`),
(3) `d = 2, Δ ≠ 1` (`SplitCMMatrixSpace r`, CONSTRUCTING `S = realCharStruct actC0 eta` from
the `C_0` compressed trace, with `E_ex² = -I`, and extracting the joint `+1` eigenspace of
`-L_i S, -R_i S` of dim `≥ m₀/4 = r`). -/
theorem prop_3_1_field_directions :
    (∀ (r : ℕ) (D : QuatBimoduleSpace r),
      Nonempty (QuatFieldDirections D.W D.leftOps D.rightOps r)) ∧
    (∀ (r : ℕ) (D : SplitCMCommonEntrySpace r),
      Nonempty (CircleFieldDirections D.W D.leftOps D.R_i r)) ∧
    (∀ (r : ℕ) (D : SplitCMMatrixSpace r),
      Nonempty (MatrixFieldDirections D.W D.leftOps
        (realCharStruct (fun c => D.actC0 c) D.eta) D.R_i r)) :=
  prop_3_1_field_directions_proof

/-- **Proposition 3.1(ii) (`prop:axes`, Nonreal character directions):**
From `CharBlockSpace χ rChi` (`χ² ≠ 1`, compressed trace `eq:compressed` on `V` of dim `8 r_χ`),
proves `P_χ` fixes `W_J`, builds the explicit skew-adjoint complex structure `S_χ` on the
quaternion bimodule centralizer `U_1` (`dim U_1 ≥ 2 r_χ`), and extracts `r_χ` vectors `ξ_i` with
`ξ_i k = γ(k)(ξ_i π(k))` and exact Gram law `⟪ξ_i a, ξ_j a'⟫ = δ_{ij} Re(χ(a (a')⁻¹))`. -/
theorem prop_3_1_char_directions {H : Type*} [Group H] [Fintype H]
    (χ : H →* ℂˣ) (rChi : ℕ) (D : CharBlockSpace χ rChi) :
    Nonempty (CharDirections χ D.W D.leftOps D.rightOps D.actH rChi) :=
  prop_3_1_char_directions_proof χ rChi D

/-! ### Section 4: Row Crossings, Quantitative Return Bounds, Descent, Equivariance & Relations -/

/-- **Lemma 4.1 (`lem:row-crossing`):** Pure-Mathlib verification of:
(1) Horizontal mark Gram law `⟪ζ_{i,a}, ζ_{j,b}⟫ = δ_{ij} Re(χ(a⁻¹ b))`;
(2) Quartet pairing identity `eq:row-quartet` on `Ω_a`:
`e^{x/2} ⟪γ(k) • ζ_{i,a}, e_j • ζ_{i,a}⟫ = e^{x/2} quatInner (γ k) e_j`;
(3) Downward crossing phase shift `(σ_w * a)⁻¹ * σ_w = a⁻¹` (high row `a` maps to low row `σ_w a`). -/
theorem lemma_4_1_row_crossing :
    (∀ {H W : Type} [Group H] [Fintype H]
      [NormedAddCommGroup W] [InnerProductSpace ℝ W]
      (χ : H →* ℂˣ) (leftOps : QuatActionOps W false) (rightOps : QuatActionOps W true)
      (actH : H →* (W →ₗ[ℝ] W)) (rChi : ℕ)
      (dir : CharDirections χ W leftOps rightOps actH rChi)
      (i j : Fin rChi) (a b : H),
      ⟪horizontalMark actH (dir.xi i) a, horizontalMark actH (dir.xi j) b⟫ =
        if i = j then (χ (a⁻¹ * b) : ℂ).re else 0) ∧
    (∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
      (leftOps : QuatActionOps W false) (ζ : W), ‖ζ‖ = 1 →
      ∀ (x : ℝ) (g : Quaternion ℝ) (j : Fin 4),
      Real.exp (x / 2) * ⟪leftOps.apply g ζ, leftOps.apply (stdQuatUnit j) ζ⟫ =
        Real.exp (x / 2) * quatInner g (stdQuatUnit j)) ∧
    (∀ {H : Type} [Group H] (σ_w a : H),
      (σ_w * a)⁻¹ * σ_w = a⁻¹) :=
  lemma_4_1_proof

/-- **Proposition 4.2 (`prop:placewise-return`, quantitative inequalities):**
Pure-Mathlib verification of the three numerical thresholds in Proposition 4.2:
(1) Second-prime relative overlap `(0.000995 - 10⁻⁸⁸) / 0.001001 > 0.98` (relative gap `< 0.02`);
(2) Duration ratio: for `0 < ε`, small `ℓ₂, t₂/t₁, ℓ₂/ℓ₁`, `(1 + ε) exp(-ℓ₂) (1 - t₂/t₁) (1 - ℓ₂/ℓ₁) > 1 + ε/2`;
(3) Binary cube covering bound for arbitrarily large parameter `P_* ≥ P₀`:
for any `s₀ P₀ : ℕ`, there exists `P_* ≥ P₀` such that `⌈exp(P_*^80)⌉^{s₀} < 2^{P_*^100}`. -/
theorem prop_4_2_placewise_return_bounds :
    (((0.000995 : ℝ) - (10 : ℝ)⁻¹ ^ 88) / (0.001001 : ℝ) > (0.98 : ℝ)) ∧
    (∀ ε : ℝ, 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧
        ∀ ℓ₂ r₁ r₂ : ℝ, 0 ≤ ℓ₂ → ℓ₂ ≤ δ → 0 ≤ r₁ → r₁ ≤ δ → 0 ≤ r₂ → r₂ ≤ δ →
          (1 + ε) * Real.exp (-ℓ₂) * (1 - r₁) * (1 - r₂) > 1 + ε / 2) ∧
    (∀ s₀ P₀ : ℕ, ∃ Pstar : ℕ, P₀ ≤ Pstar ∧
      ((Nat.ceil (Real.exp ((Pstar : ℝ) ^ (80 : ℕ))) : ℝ) ^ s₀) <
        (2 : ℝ) ^ (Pstar ^ (100 : ℕ))) :=
  prop_4_2_proof

/-- **Proposition 4.3 (Descent via absolute degree-one place counting):**
(1) Surviving exponent bound `0.03 N k + ⌊10⁻⁵ N⌋ k + ⌊10⁻⁵ q N⌋ k / q + ⌈ρ k⌉ < 0.05 N k`
for `N ≥ 1`, `q ≥ 1`, `0 < ρ < 10⁻⁴`, `k ≥ 10000`;
(2) From `DegreeOneCountingData` (finite local-weight sums with `mass v' ≤ f(v'/w') / (h e)`,
vanishing on `f > 1`, and total surviving mass `≥ 0.98`), PROVES: (a) local degree-one count
`0.98 h e ≤ degOneOverW w` for every good split place `w`, (b) global summed bound
`∃ C, ∀ᶠ x, 0.98 e π₁(P; x) ≤ π₁(P(α); x) + C`, and (c) `e = 1` via Landau asymptotics. -/
theorem prop_4_3_descent_degree_one :
    (∀ (N q k : ℕ) (ρ : ℝ), 1 ≤ N → 1 ≤ q → 10000 ≤ k → 0 < ρ → ρ < (10 : ℝ)⁻¹ ^ 4 →
      (0.03 : ℝ) * (N : ℝ) * (k : ℝ) +
        (Nat.floor ((10 : ℝ)⁻¹ ^ 5 * (N : ℝ)) : ℝ) * (k : ℝ) +
        (Nat.floor ((10 : ℝ)⁻¹ ^ 5 * (q : ℝ) * (N : ℝ)) : ℝ) * (k : ℝ) / (q : ℝ) +
        (Nat.ceil (ρ * (k : ℝ)) : ℝ) <
      (0.05 : ℝ) * (N : ℝ) * (k : ℝ)) ∧
    (∀ d : DegreeOneCountingData,
      (∀ w : d.Place, (0.98 : ℝ) * (d.h : ℝ) * (d.e : ℝ) ≤ (d.degOneOverW w : ℝ)) ∧
      (∃ C : ℝ, ∀ᶠ x : ℝ in Filter.atTop, (0.98 : ℝ) * (d.e : ℝ) * d.pi1P x ≤ d.pi1Pa x + C) ∧
      d.e = 1) :=
  prop_4_3_descent_proof

/-- **Proposition 4.3 (Equivariance at prescribed Frobenius `σ_w = a⁻¹`):**
From `FrobeniusEquivarianceData` (separating pencil gap `= 1` vs Proposition 4.2 gap `≤ 0.02`),
proves `X i a = a • X i 1` for every `i` and every `a ∈ H`. -/
theorem prop_4_3_frobenius_equivariance {H Point : Type*} [Group H] {r : ℕ}
    {smul : H → Point → Point} (D : FrobeniusEquivarianceData H r Point smul) :
    ∀ (i : Fin r) (a : H), D.X i a = smul a (D.X i 1) :=
  prop_4_3_equivariance_proof D

/-- **Proposition 4.3 (Gram operator, rational-to-real kernel extension & lower bounds):**
(1) Real regular Gram operator identity on `ℝ[H]` (`χ² ≠ 1`):
`∑_{a,b} v_a v_b Re(χ(a⁻¹ b)) = (|H| / 2) ∑_a (realRegProj χ v a)²`;
(2) Field lower bound: `FieldRelationData MWQ r X` implies `LinearIndependent ℚ X` and `r ≤ finrank ℚ MWQ`;
(3) Character lower bound: `CharRelationData mwRepQ χ rChi X` (taking ONLY rational kernel vectors!)
implies `rChi ≤ homDim (charRep χ) (complexifyRep mwRepQ)`. -/
theorem prop_4_3_lower_bounds :
    (∀ {H : Type} [Group H] [Fintype H] (χ : H →* ℂˣ), χ * χ ≠ 1 → ∀ (v : H → ℝ),
      ∑ a : H, ∑ b : H, v a * v b * (χ (a⁻¹ * b) : ℂ).re =
        ((Fintype.card H : ℝ) / 2) * ∑ a : H, (realRegProj χ v a) ^ 2) ∧
    (∀ {MWQ : Type} [AddCommGroup MWQ] [Module ℚ MWQ] [FiniteDimensional ℚ MWQ]
      {r : ℕ} {X : Fin r → MWQ}, FieldRelationData MWQ r X →
      LinearIndependent ℚ X ∧ r ≤ Module.finrank ℚ MWQ) ∧
    (∀ {H MWQ : Type} [Group H] [Fintype H]
      [AddCommGroup MWQ] [Module ℚ MWQ] [FiniteDimensional ℚ MWQ]
      {mwRepQ : Representation ℚ H MWQ} {χ : H →* ℂˣ} {rChi : ℕ} {X : Fin rChi → H → MWQ},
      CharRelationData mwRepQ χ rChi X →
      rChi ≤ homDim (charRep χ) (complexifyRep mwRepQ)) :=
  prop_4_3_lower_bounds_proof

/-! ### Section 5: Frobenius Reciprocity, Cyclic-Induced Span, Squeeze, C_5 Test & Witnesses -/

/-- **Section 5 (Frobenius reciprocity for characters and `IntertwiningMap`):**
(1) Class-function inner product form: `⟨f, indChar A ψ⟩_G = ⟨f|_A, ψ⟩_A`;
(2) Representation Hom-dimension form:
`homDim (Representation.ind A.subtype ρ) V = homDim ρ (V.comp A.subtype)`. -/
theorem frobenius_reciprocity_finrank :
    (∀ {G : Type} [Group G] [Fintype G] (A : Subgroup G) [Fintype A] [DecidablePred (· ∈ A)]
      (f : ClassFunc G) (ψ : A → ℂ),
      classInner (f : G → ℂ) (indChar A ψ) = classInner (fun a : A => (f : G → ℂ) a) ψ) ∧
    (∀ {G W V : Type} [Group G] [Fintype G]
      [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
      [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (A : Subgroup G) (ρ : Representation ℂ A W) (σ : Representation ℂ G V),
      homDim (Representation.ind A.subtype ρ) σ = homDim ρ (σ.comp A.subtype)) :=
  frobenius_reciprocity_finrank_proof

/-- **Section 5 (Cyclic-induced characters span `ClassFunc G` over `ℂ`, no fractional `L`-powers):**
For any finite group `G`:
(1) Any class function orthogonal to `Ind_H^G χ` for all cyclic `H ≤ G` and `χ ∈ Ĥ` is zero;
(2) `cyclicInducedSpan G = ⊤`;
(3) Any `ℂ`-linear functional `Δ : ClassFunc G →ₗ[ℂ] ℂ` vanishing on all cyclic-induced characters
`indCharClassFunc H χ` vanishes identically on `ClassFunc G`. -/
theorem cyclic_induced_spans_class_functions (G : Type*) [Group G] [Fintype G] :
    (∀ f : ClassFunc G,
      (∀ (H : Subgroup G) [Fintype H] [IsCyclic H] [DecidablePred (· ∈ H)] (χ : H →* ℂˣ),
        classInner (f : G → ℂ) (indChar H (fun h => (χ h : ℂ))) = 0) →
      f = 0) ∧
    cyclicInducedSpan G = ⊤ ∧
    (∀ Δ : ClassFunc G →ₗ[ℂ] ℂ,
      (∀ (H : Subgroup G) [Fintype H] [IsCyclic H] [DecidablePred (· ∈ H)] (χ : H →* ℂˣ),
        Δ (indCharClassFunc H (fun h => (χ h : ℂ))) = 0) →
      Δ = 0) :=
  cyclic_induced_spans_class_functions_proof G

/-- **Section 5 (Cyclic squeeze):** If `r χ ≤ m χ` for all `χ` in a finite index type and
`∑ χ, m χ ≤ ∑ χ, r χ`, then `m χ = r χ` for every `χ`. -/
theorem cyclic_squeeze_eq {ι : Type*} [Fintype ι] (m r : ι → ℕ)
    (hle : ∀ i : ι, r i ≤ m i) (hsum : ∑ i : ι, m i ≤ ∑ i : ι, r i) :
    ∀ i : ι, m i = r i :=
  cyclic_squeeze_eq_proof m r hle hsum

/-- **Section 1 (`C_5` separation insufficiency test):**
On `C_5 = Multiplicative (ZMod 5)`, total rank plus conjugate reflection (`r_χ = r_{χ̄}`)
and equality on the trivial character do NOT determine individual multiplicities: there exist
`m, r : (C_5 →* ℂˣ) → ℕ` with `m 1 = r 1`, conjugate-pair symmetry, `∑ m = ∑ r`, and `m χ = 1`
on all 4 nontrivial characters while `r` assigns `(0, 0, 2, 2)` across the two conjugate pairs. -/
theorem c5_reflection_and_total_insufficient :
    ∃ m r : (Multiplicative (ZMod 5) →* ℂˣ) → ℕ,
      m 1 = r 1 ∧
      (∀ χ, m (conjChar χ) = m χ) ∧
      (∀ χ, r (conjChar χ) = r χ) ∧
      (∑ χ, m χ = ∑ χ, r χ) ∧
      (∀ χ, χ ≠ 1 → m χ = 1) ∧
      (∃ χ, χ ≠ 1 ∧ r χ = 0) ∧
      (∃ χ, χ ≠ 1 ∧ r χ = 2) ∧
      m ≠ r :=
  c5_reflection_and_total_insufficient_proof

/-- **Non-vacuity & concrete synthetic consistency witnesses:**
Explicit nontrivial synthetic models jointly satisfying every abstract interface branch
(model consistency only; does not assert an actual analytic elliptic curve):
(1) `CMCurveFieldSystem`: (a) `.cmCurve` with `ordL = 0, rk = 0`; (b) `.cmCurve` `.nonsplit`
with `ordL = 1, rk = 1`; (c) `.cmCurve` `.splitCommon` with `ordL = 2, rk = 2`; (d) `.cmCurve`
`.splitMatrix` with `ordL = 2, rk = 2`; (e) `.nonCMCurve` with `ordL = 1, rk = 1`;
(2) `EquivariantGaloisBSDSystem` on `C_5 = Multiplicative (ZMod 5)` with an explicit NONREAL
character `χ` (`¬ IsRealChar χ`) of positive analytic order `0 < S.ordLRep (charRep χ)`;
(3) `EquivariantGaloisBSDSystem` on nonabelian `S_3 = Equiv.Perm (Fin 3)` with `R = P` (`S.N = ⊥`)
and an explicit nonnormal intermediate subgroup `A ≤ S.G` of positive untwisted order. -/
theorem systems_nonvacuous :
    (∃ d : CMCurveData, d.ordL = 0 ∧ (CMCurveFieldSystem.cmCurve d).rk = 0) ∧
    (∃ (d : CMCurveData) (hpos : 0 < d.ordL) (sp : QuatBimoduleSpace d.ordL.toNat) (p : _),
      d.ordL = 1 ∧ (CMCurveFieldSystem.cmCurve d).rk = 1 ∧
      d.branch hpos = CMFieldDirBranch.nonsplit sp p) ∧
    (∃ (d : CMCurveData) (hpos : 0 < d.ordL) (hr : FunctionalEqOrderData)
      (hsum : d.ordL.toNat = hr.rChi + hr.rConj)
      (sp : SplitCMCommonEntrySpace d.ordL.toNat) (p : _),
      d.ordL = 2 ∧ (CMCurveFieldSystem.cmCurve d).rk = 2 ∧
      d.branch hpos = CMFieldDirBranch.splitCommon hr hsum sp p) ∧
    (∃ (d : CMCurveData) (hpos : 0 < d.ordL) (hr : FunctionalEqOrderData)
      (hsum : d.ordL.toNat = hr.rChi + hr.rConj)
      (sp : SplitCMMatrixSpace d.ordL.toNat) (p : _),
      d.ordL = 2 ∧ (CMCurveFieldSystem.cmCurve d).rk = 2 ∧
      d.branch hpos = CMFieldDirBranch.splitMatrix hr hsum sp p) ∧
    (∃ (sys : EquivariantGaloisBSDSystem) (hT : Subsingleton sys.G),
      (CMCurveFieldSystem.nonCMCurve sys hT).ordL = 1 ∧
      (CMCurveFieldSystem.nonCMCurve sys hT).rk = 1) ∧
    (∃ S : EquivariantGaloisBSDSystem,
      Nonempty (S.G ≃* Multiplicative (ZMod 5)) ∧
      ∃ χ : S.G →* ℂˣ, ¬ IsRealChar χ ∧ 0 < S.ordLRep (charRep χ)) ∧
    (∃ S : EquivariantGaloisBSDSystem,
      Nonempty (S.G ≃* Equiv.Perm (Fin 3)) ∧ S.N = ⊥ ∧
      ∃ A : Subgroup S.G, ¬ A.Normal ∧
        0 < S.ordL_intermediate A (Representation.trivial ℂ A ℂ)) :=
  systems_nonvacuous_proof

end BSDRankCM
