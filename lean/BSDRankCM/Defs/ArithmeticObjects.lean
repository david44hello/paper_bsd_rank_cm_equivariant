-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BSDRankCM.Defs.CyclicSpan
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

namespace BSDRankCM

open scoped TensorProduct

/-! ### Concrete Number-Field, Elliptic-Curve, Mordell–Weil, Galois, and L-Series Definitions -/

/-- A number field `F` is a **CM field** if it is totally complex and is a quadratic extension
of its maximal totally real subfield `NumberField.maximalRealSubfield F`. -/
def IsCMField (F : Type*) [Field F] [NumberField F] : Prop :=
  NumberField.IsTotallyComplex F ∧
    Module.finrank (NumberField.maximalRealSubfield F) F = 2

/-- A number field `F` is totally real or CM. -/
def IsTotallyRealOrCM (F : Type*) [Field F] [NumberField F] : Prop :=
  NumberField.IsTotallyReal F ∨ IsCMField F

/-- Base change of an elliptic Weierstrass curve along a field extension remains elliptic. -/
instance instIsEllipticBaseChange {F P : Type*} [Field F] [Field P] [Algebra F P]
    (E : WeierstrassCurve F) [E.IsElliptic] : (E.baseChange P).IsElliptic := by
  refine ⟨?_⟩
  change IsUnit (E.map (algebraMap F P)).Δ
  rw [WeierstrassCurve.map_Δ]
  exact E.isUnit_Δ.map (algebraMap F P)

open Classical in
/-- An algebraic endomorphism of an elliptic curve `E/F` over `F̄ = AlgebraicClosure F`:
a group homomorphism on `E(F̄)` represented outside a finite set of `x`-coordinates
by rational functions `(p₁(x)/q₁(x), (p₂(x) + y * p₃(x))/q₂(x))` with `q₁, q₂ ≠ 0`. -/
def IsAlgebraicEndomorphism {F : Type*} [Field F]
    (E : WeierstrassCurve F) [E.IsElliptic]
    (φ : (E.baseChange (AlgebraicClosure F)).toAffine.Point →+
         (E.baseChange (AlgebraicClosure F)).toAffine.Point) : Prop :=
  ∃ (p₁ q₁ p₂ p₃ q₂ : Polynomial (AlgebraicClosure F)),
    q₁ ≠ 0 ∧ q₂ ≠ 0 ∧
    ∀ (x y : AlgebraicClosure F)
      (h : (E.baseChange (AlgebraicClosure F)).toAffine.Nonsingular x y),
      q₁.eval x ≠ 0 → q₂.eval x ≠ 0 →
      ∃ h' : (E.baseChange (AlgebraicClosure F)).toAffine.Nonsingular
          (p₁.eval x / q₁.eval x) ((p₂.eval x + y * p₃.eval x) / q₂.eval x),
        φ (WeierstrassCurve.Affine.Point.some x y h) =
          WeierstrassCurve.Affine.Point.some (p₁.eval x / q₁.eval x)
            ((p₂.eval x + y * p₃.eval x) / q₂.eval x) h'

open Classical in
/-- An elliptic curve `E/F` has **geometric complex multiplication** (`End_{F̄}(E) ≠ ℤ`)
if it admits an algebraic endomorphism over `AlgebraicClosure F` that is not multiplication
by any integer `n : ℤ`. -/
def HasGeometricCM {F : Type*} [Field F]
    (E : WeierstrassCurve F) [E.IsElliptic] : Prop :=
  ∃ φ : (E.baseChange (AlgebraicClosure F)).toAffine.Point →+
        (E.baseChange (AlgebraicClosure F)).toAffine.Point,
    IsAlgebraicEndomorphism E φ ∧ ∀ n : ℤ, ∃ pt, φ pt ≠ n • pt

/-- Rational Mordell–Weil vector space `E(F) ⊗_ℤ ℚ` of an elliptic curve `E/F`,
built directly from Mathlib's `AddCommGroup` on `E.toAffine.Point`. -/
abbrev MordellWeilQ {F : Type*} [Field F] [DecidableEq F]
    (E : WeierstrassCurve F) [E.IsElliptic] : Type _ :=
  TensorProduct ℤ ℚ E.toAffine.Point

/-- Mordell–Weil rank `rk E(F) = dim_ℚ (E(F) ⊗_ℤ ℚ)` of an elliptic curve `E/F`. -/
noncomputable def mordellWeilRank {F : Type*} [Field F] [DecidableEq F]
    (E : WeierstrassCurve F) [E.IsElliptic] : ℕ :=
  Module.finrank ℚ (MordellWeilQ E)

/-- The genuine left Galois action of `Gal(P/F) = (P ≃ₐ[F] P)` on `E(P) ⊗_ℤ ℚ`,
constructed directly from `WeierstrassCurve.Affine.Point.map`. -/
noncomputable def mwGaloisRep {F P : Type*} [Field F] [Field P] [DecidableEq F] [DecidableEq P]
    [Algebra F P] (E : WeierstrassCurve F) [E.IsElliptic] :
    Representation ℚ (P ≃ₐ[F] P) (MordellWeilQ (E.baseChange P)) where
  toFun σ :=
    let ptHom : (E.baseChange P).toAffine.Point →+ (E.baseChange P).toAffine.Point :=
      WeierstrassCurve.Affine.Point.map (W' := E.toAffine) σ.toAlgHom
    LinearMap.baseChange ℚ ptHom.toIntLinearMap
  map_one' := by
    ext pt
    change (1 : ℚ) ⊗ₜ[ℤ] (WeierstrassCurve.Affine.Point.map (W' := E.toAffine) (1 : P ≃ₐ[F] P).toAlgHom pt) =
      (1 : ℚ) ⊗ₜ[ℤ] pt
    have h1 : WeierstrassCurve.Affine.Point.map (W' := E.toAffine) (1 : P ≃ₐ[F] P).toAlgHom pt = pt := by
      cases pt <;> rfl
    rw [h1]
  map_mul' σ₁ σ₂ := by
    ext pt
    change (1 : ℚ) ⊗ₜ[ℤ] (WeierstrassCurve.Affine.Point.map (W' := E.toAffine) (σ₁ * σ₂).toAlgHom pt) =
      (1 : ℚ) ⊗ₜ[ℤ] (WeierstrassCurve.Affine.Point.map (W' := E.toAffine) σ₁.toAlgHom
        (WeierstrassCurve.Affine.Point.map (W' := E.toAffine) σ₂.toAlgHom pt))
    have hmul :
        WeierstrassCurve.Affine.Point.map (W' := E.toAffine) (σ₁ * σ₂).toAlgHom pt =
        WeierstrassCurve.Affine.Point.map (W' := E.toAffine) σ₁.toAlgHom
          (WeierstrassCurve.Affine.Point.map (W' := E.toAffine) σ₂.toAlgHom pt) := by
      cases pt <;> rfl
    rw [hmul]

/-! ### Entire Analytic Continuation, Order at `s = 1`, and Twisted Euler Products -/

/-- `L : ℂ → ℂ` is **entire** (`AnalyticOnNhd ℂ L Set.univ`) with exact nonnegative vanishing
order `ordAtOne : ℤ` at `s = 1`, witnessed by a nonzero finite leading limit
`lim_{s → 1, s ≠ 1} L(s) / (s - 1)^{ordAtOne} = c ≠ 0`. -/
def HasOrderAtOne (L : ℂ → ℂ) (ordAtOne : ℤ) : Prop :=
  AnalyticOnNhd ℂ L Set.univ ∧
  0 ≤ ordAtOne ∧
  ∃ c : ℂ, c ≠ 0 ∧
    Filter.Tendsto (fun s : ℂ => L s / (s - 1) ^ ordAtOne.toNat)
      (nhdsWithin 1 ({1}ᶜ : Set ℂ)) (nhds c)

/-- Entire analytic continuation and exact order of vanishing `ordAtOne` at `s = 1` of Mathlib's
genuine elliptic-curve L-series `E.LSeries` over a number field `K` (including bad Euler factors).
Because `Lcont` is required to be entire (`AnalyticOnNhd ℂ Lcont Set.univ`), the identity theorem
pins BOTH `Lcont` on all of `ℂ` AND `ordAtOne` uniquely from `E.LSeries`! -/
def IsAnalyticContinuationOfLSeries {K : Type*} [Field K] [NumberField K]
    (E : WeierstrassCurve K) (Lcont : ℂ → ℂ) (ordAtOne : ℤ) : Prop :=
  HasOrderAtOne Lcont ordAtOne ∧
  (∀ s : ℂ, (3 / 2 : ℝ) < s.re → Lcont s = E.LSeries s)

/-- Arithmetic Frobenius condition at a prime `P_up` of `𝓞 P` lying over `p` of `𝓞 F`:
`σ ∈ Gal(P/F)` preserves `P_up` and satisfies `σ(x) ≡ x^{q_p} (mod P_up)` for all `x ∈ 𝓞 P`,
where `q_p = |κ_p|` is the residue field cardinality at `p`. -/
def IsArithmeticFrobeniusAt {F P : Type*} [Field F] [NumberField F]
    [Field P] [NumberField P] [Algebra F P]
    (p : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F))
    (P_up : Ideal (NumberField.RingOfIntegers P))
    (σ : P ≃ₐ[F] P) : Prop :=
  let q_p : ℕ := Nat.card (IsLocalRing.ResidueField (p.adicCompletionIntegers F))
  (∀ x : NumberField.RingOfIntegers P, x ∈ P_up →
    ∃ y ∈ P_up, (y : P) = σ (x : P)) ∧
  (∀ x : NumberField.RingOfIntegers P,
    ∃ y ∈ P_up, (y : P) = σ (x : P) - (x : P) ^ q_p)

/-- Twisted good local Euler polynomial `det(I - a_p ρ(g) T + q_p ρ(g)² T²) ∈ ℂ[T]` at a
good unramified prime `p` with arithmetic Frobenius `g ∈ Gal(P/F)`.
Matches the manuscript convention: twisting `H¹(E)` by `ρ^∨` with geometric Frobenius acts on
the local polynomial via `ρ(g)` for arithmetic Frobenius `g`, giving linear coefficient
`-a_p tr(ρ(g))`, and reducing to Mathlib's `WeierstrassCurve.localPolynomial` when `ρ` is the
trivial 1-dimensional representation. -/
noncomputable def twistedGoodLocalPoly {F P W : Type*} [Field F] [NumberField F]
    [Field P] [Algebra F P]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (E : WeierstrassCurve F)
    (p : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F))
    (ρ : Representation ℂ (P ≃ₐ[F] P) W) (g : P ≃ₐ[F] P) : Polynomial ℂ :=
  let R_p := p.adicCompletionIntegers F
  let K_p := p.adicCompletion F
  let Wmin := (E.baseChange K_p).minimal R_p
  let q_p : ℤ := Nat.card (IsLocalRing.ResidueField R_p)
  let a_p : ℤ := q_p + 1 - Nat.card (Wmin.reduction R_p).toAffine.Point
  let b := Module.finBasis ℂ W
  let M : Matrix (Fin (Module.finrank ℂ W)) (Fin (Module.finrank ℂ W)) ℂ :=
    LinearMap.toMatrix b b (ρ g)
  let M2 := M * M
  Matrix.det fun i j =>
    (if i = j then (1 : Polynomial ℂ) else 0) -
    Polynomial.C ((a_p : ℂ) * M i j) * Polynomial.X +
    Polynomial.C ((q_p : ℂ) * M2 i j) * Polynomial.X ^ 2

/-- Entire analytic continuation and exact vanishing order `ordAtOne` at `s = 1` of the twisted
elliptic L-series `L(E/F, ρ, s)` for a finite-dim complex rep `ρ` of `Gal(P/F)`:
1. `HasOrderAtOne Lcont ordAtOne` (entire on `ℂ`, `ordAtOne ≥ 0`, nonzero leading limit at `1`);
2. There exists a family of local Euler polynomials `localPoly : HeightOneSpectrum (𝓞 F) → ℂ[T]`
   whose local Lean check at bad/ramified primes is constant term `1` (`(localPoly p).eval 0 = 1`;
   the full inertia-invariant monodromy-kernel factor
   `det(1 - Frob_p^{geom} T | (V_ℓ(E) ⊗ ρ^∨)^{I_p})` is supplied by `GoelGRH v6 §3.2`);
3. At EVERY prime `p` where `E` has good reduction and `p` is unramified in `P/F`, for every
   maximal ideal `P_up` of `𝓞 P` lying over `p` and every arithmetic Frobenius `g` at `P_up`,
   `localPoly p = twistedGoodLocalPoly E p ρ g`;
4. On `{s | 3/2 < Re s}`, `Lcont s` equals Mathlib's `LSeries` of the Euler product
   `∏_p localPoly(p, q_p^{-s})^{-1}`. -/
def IsAnalyticContinuationOfTwistedLSeries {F P W : Type*}
    [Field F] [NumberField F] [Field P] [NumberField P] [Algebra F P]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (E : WeierstrassCurve F)
    (ρ : Representation ℂ (P ≃ₐ[F] P) W)
    (Lcont : ℂ → ℂ) (ordAtOne : ℤ) : Prop :=
  HasOrderAtOne Lcont ordAtOne ∧
  ∃ localPoly : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F) → Polynomial ℂ,
    (∀ p, (localPoly p).eval 0 = 1) ∧
    (∀ (p : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)),
      ((E.baseChange (p.adicCompletion F)).minimal (p.adicCompletionIntegers F)).HasGoodReduction
        (p.adicCompletionIntegers F) →
      ∀ (P_up : Ideal (NumberField.RingOfIntegers P)),
        P_up.IsMaximal →
        P_up.comap (NumberField.RingOfIntegers.mapRingHom (algebraMap F P)) = p.asIdeal →
        ¬ (Ideal.map (NumberField.RingOfIntegers.mapRingHom (algebraMap F P)) p.asIdeal ≤
            P_up ^ 2) →
        ∀ g : P ≃ₐ[F] P, IsArithmeticFrobeniusAt p P_up g →
          localPoly p = twistedGoodLocalPoly E p ρ g) ∧
    (∀ s : ℂ, (3 / 2 : ℝ) < s.re →
      Lcont s = LSeries (ArithmeticFunction.eulerProduct fun p =>
        ArithmeticFunction.ofPowerSeries
          (Nat.card (IsLocalRing.ResidueField (p.adicCompletionIntegers F)))
          (PowerSeries.invOfUnit (localPoly p) 1)) s)

/-! ### Proved Uniqueness, Product Additivity & Concrete Coordinate-Degree Descent Lemmas -/

/-- The punctured neighborhood filter `nhdsWithin 1 {1}ᶜ` on `ℂ` is nontrivial (`NeBot`). -/
lemma nhdsWithin_one_compl_neBot : Filter.NeBot (nhdsWithin (1 : ℂ) ({1}ᶜ : Set ℂ)) := by
  rw [nhdsWithin_neBot]
  intro s hs
  rcases Metric.mem_nhds_iff.mp hs with ⟨ε, hε, hball⟩
  refine ⟨1 + (ε / 2 : ℝ), hball ?_, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm]
    have hnorm : ‖(1 + (ε / 2 : ℝ) : ℂ) - 1‖ = ε / 2 := by
      rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    rw [hnorm]
    linarith
  · intro hmem
    have h1 : (1 + (ε / 2 : ℝ) : ℂ) = 1 := hmem
    have h2 : ((ε / 2 : ℝ) : ℂ) = 0 := by linear_combination h1
    have h3 : ε / 2 = 0 := by exact_mod_cast h2
    linarith

/-- Uniqueness of vanishing order at `s = 1` for a fixed entire function `L`. -/
lemma hasOrderAtOne_unique {L : ℂ → ℂ} {n₁ n₂ : ℤ}
    (h₁ : HasOrderAtOne L n₁) (h₂ : HasOrderAtOne L n₂) : n₁ = n₂ := by
  have : Filter.NeBot (nhdsWithin (1 : ℂ) ({1}ᶜ : Set ℂ)) := nhdsWithin_one_compl_neBot
  rcases h₁ with ⟨_, hn₁_nn, c₁, hc₁_ne, ht₁⟩
  rcases h₂ with ⟨_, hn₂_nn, c₂, hc₂_ne, ht₂⟩
  have haux : ∀ {a b : ℕ} {ca cb : ℂ}, ca ≠ 0 →
      Filter.Tendsto (fun s : ℂ => L s / (s - 1) ^ a) (nhdsWithin 1 ({1}ᶜ : Set ℂ)) (nhds ca) →
      Filter.Tendsto (fun s : ℂ => L s / (s - 1) ^ b) (nhdsWithin 1 ({1}ᶜ : Set ℂ)) (nhds cb) →
      a ≤ b → a = b := by
    intro a b ca cb hca hta htb hab
    by_contra hne
    have hlt : a < b := Nat.lt_of_le_of_ne hab hne
    set d := b - a
    have hd_pos : 0 < d := Nat.sub_pos_of_lt hlt
    have hab_eq : a + d = b := Nat.add_sub_of_le hab
    have hpow : Filter.Tendsto (fun s : ℂ => (s - 1) ^ d)
        (nhdsWithin 1 ({1}ᶜ : Set ℂ)) (nhds 0) := by
      have hsub : Filter.Tendsto (fun s : ℂ => s - 1)
          (nhdsWithin 1 ({1}ᶜ : Set ℂ)) (nhds (1 - 1)) :=
        (continuous_id.sub continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      simpa [sub_self, zero_pow (Nat.ne_of_gt hd_pos)] using hsub.pow d
    have hprod : Filter.Tendsto (fun s : ℂ => (L s / (s - 1) ^ b) * (s - 1) ^ d)
        (nhdsWithin 1 ({1}ᶜ : Set ℂ)) (nhds 0) := by
      simpa [mul_zero] using htb.mul hpow
    have hev : (fun s : ℂ => L s / (s - 1) ^ a) =ᶠ[nhdsWithin 1 ({1}ᶜ : Set ℂ)]
        (fun s : ℂ => (L s / (s - 1) ^ b) * (s - 1) ^ d) := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs
      rw [← hab_eq, pow_add]
      field_simp [hs1]
    have ht0 : Filter.Tendsto (fun s : ℂ => L s / (s - 1) ^ a)
        (nhdsWithin 1 ({1}ᶜ : Set ℂ)) (nhds 0) := hprod.congr' hev.symm
    exact hca (tendsto_nhds_unique hta ht0)
  have hnat : n₁.toNat = n₂.toNat := by
    rcases le_total n₁.toNat n₂.toNat with hle | hle
    · exact haux hc₁_ne ht₁ ht₂ hle
    · exact (haux hc₂_ne ht₂ ht₁ hle).symm
  omega

/-- Product additivity of `HasOrderAtOne`: multiplying two entire functions adds their
vanishing orders at `s = 1`. -/
lemma hasOrderAtOne_mul {L₁ L₂ : ℂ → ℂ} {n₁ n₂ : ℤ}
    (h₁ : HasOrderAtOne L₁ n₁) (h₂ : HasOrderAtOne L₂ n₂) :
    HasOrderAtOne (fun s => L₁ s * L₂ s) (n₁ + n₂) := by
  rcases h₁ with ⟨ha₁, hn₁, c₁, hc₁, ht₁⟩
  rcases h₂ with ⟨ha₂, hn₂, c₂, hc₂, ht₂⟩
  refine ⟨ha₁.mul ha₂, add_nonneg hn₁ hn₂, c₁ * c₂, mul_ne_zero hc₁ hc₂, ?_⟩
  have htoNat : (n₁ + n₂).toNat = n₁.toNat + n₂.toNat := by omega
  rw [htoNat]
  have hfun : (fun s : ℂ => L₁ s * L₂ s / (s - 1) ^ (n₁.toNat + n₂.toNat)) =
      (fun s : ℂ => (L₁ s / (s - 1) ^ n₁.toNat) * (L₂ s / (s - 1) ^ n₂.toNat)) := by
    funext s
    rw [pow_add]
    ring
  rw [hfun]
  exact ht₁.mul ht₂

/-- **Identity-theorem uniqueness of entire analytic continuation & vanishing order at `s = 1`**:
if two entire functions `L₁, L₂` both continue Mathlib's `E.LSeries` from `{Re s > 3/2}` with
orders `n₁, n₂` at `1`, then `L₁ = L₂` on all of `ℂ` and `n₁ = n₂`. -/
theorem analyticContinuation_ordAtOne_unique {K : Type*} [Field K] [NumberField K]
    (E : WeierstrassCurve K) {L₁ L₂ : ℂ → ℂ} {n₁ n₂ : ℤ}
    (h₁ : IsAnalyticContinuationOfLSeries E L₁ n₁)
    (h₂ : IsAnalyticContinuationOfLSeries E L₂ n₂) :
    L₁ = L₂ ∧ n₁ = n₂ := by
  have hU_open : IsOpen {s : ℂ | (3 / 2 : ℝ) < s.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have h2_mem : (2 : ℂ) ∈ {s : ℂ | (3 / 2 : ℝ) < s.re} := by
    change (3 / 2 : ℝ) < (2 : ℂ).re
    norm_num
  have hev : L₁ =ᶠ[nhds (2 : ℂ)] L₂ :=
    Filter.eventuallyEq_of_mem (hU_open.mem_nhds h2_mem) fun s hs =>
      (h₁.2 s hs).trans (h₂.2 s hs).symm
  have hEqOn : Set.EqOn L₁ L₂ Set.univ :=
    AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      h₁.1.1 h₂.1.1 isPreconnected_univ (Set.mem_univ (2 : ℂ)) hev
  have hL : L₁ = L₂ := funext fun s => hEqOn (Set.mem_univ s)
  subst hL
  exact ⟨rfl, hasOrderAtOne_unique h₁.1 h₂.1⟩

open Classical in
/-- Concrete coordinate-degree descent on Mathlib's `WeierstrassCurve.Affine.Point`
(Proposition 4.3): if a geometric point `pt ∈ E(P̄)` is either `0` or an affine point `(x, y)`
whose coordinates satisfy `[P(x) : P] = 1` and `[P(y) : P] = 1`, then `pt` descends to a
`P`-rational point in `range (Point.map (algebraMap P P̄))`. -/
theorem point_descends_of_coord_degree_one {F P : Type*} [Field F] [Field P]
    [DecidableEq P] [Algebra F P] (E : WeierstrassCurve F) [E.IsElliptic]
    (pt : (E.baseChange (AlgebraicClosure P)).toAffine.Point)
    (hcoord : match pt with
      | .zero => True
      | .some x y _ =>
          Module.finrank P (IntermediateField.adjoin P ({x} : Set (AlgebraicClosure P))) = 1 ∧
          Module.finrank P (IntermediateField.adjoin P ({y} : Set (AlgebraicClosure P))) = 1) :
    ∃ ptP : (E.baseChange P).toAffine.Point,
      WeierstrassCurve.Affine.Point.map (W' := E.toAffine)
        (IsScalarTower.toAlgHom F P (AlgebraicClosure P)) ptP = pt := by
  have hmem_of_deg_one : ∀ z : AlgebraicClosure P,
      Module.finrank P (IntermediateField.adjoin P ({z} : Set (AlgebraicClosure P))) = 1 →
      ∃ z₀ : P, algebraMap P (AlgebraicClosure P) z₀ = z := by
    intro z hdeg
    have hfin : FiniteDimensional P (IntermediateField.adjoin P ({z} : Set (AlgebraicClosure P))) :=
      Module.finite_of_finrank_pos (by omega)
    have hle : (⊥ : IntermediateField P (AlgebraicClosure P)).toSubmodule ≤
        (IntermediateField.adjoin P ({z} : Set (AlgebraicClosure P))).toSubmodule :=
      fun x hx => (bot_le : (⊥ : IntermediateField P (AlgebraicClosure P)) ≤
        IntermediateField.adjoin P ({z} : Set (AlgebraicClosure P))) hx
    have hbot_finrank :
        Module.finrank P (⊥ : IntermediateField P (AlgebraicClosure P)).toSubmodule = 1 := by
      change Module.finrank P (⊥ : IntermediateField P (AlgebraicClosure P)) = 1
      exact (IntermediateField.botEquiv (F := P) (E := AlgebraicClosure P)).toLinearEquiv.finrank_eq.trans
        (Module.finrank_self P)
    have hsub_eq : (⊥ : IntermediateField P (AlgebraicClosure P)).toSubmodule =
        (IntermediateField.adjoin P ({z} : Set (AlgebraicClosure P))).toSubmodule :=
      Submodule.eq_of_le_of_finrank_eq hle (by
        rw [hbot_finrank]
        exact hdeg.symm)
    have hz_in : z ∈ (⊥ : IntermediateField P (AlgebraicClosure P)) := by
      change z ∈ (⊥ : IntermediateField P (AlgebraicClosure P)).toSubmodule
      rw [hsub_eq]
      exact IntermediateField.subset_adjoin P {z} (Set.mem_singleton z)
    exact IntermediateField.mem_bot.mp hz_in
  cases pt with
  | zero => exact ⟨.zero, rfl⟩
  | some x y h =>
    obtain ⟨x₀, hx₀⟩ := hmem_of_deg_one x hcoord.1
    obtain ⟨y₀, hy₀⟩ := hmem_of_deg_one y hcoord.2
    have hns : (E.baseChange P).toAffine.Nonsingular x₀ y₀ := by
      have hmap := E.toAffine.baseChange_nonsingular
        (f := IsScalarTower.toAlgHom F P (AlgebraicClosure P))
        (IsScalarTower.toAlgHom F P (AlgebraicClosure P)).injective x₀ y₀
      exact hmap.mp (by simpa [hx₀, hy₀] using h)
    refine ⟨.some x₀ y₀ hns, ?_⟩
    change WeierstrassCurve.Affine.Point.some
      (algebraMap P (AlgebraicClosure P) x₀) (algebraMap P (AlgebraicClosure P) y₀) _ =
      WeierstrassCurve.Affine.Point.some x y h
    simp [hx₀, hy₀]

/-- Every ring isomorphism between characteristic-0 fields is `ℚ`-linear. -/
def ringEquivToRatLinearEquiv {A B : Type*} [Field A] [Field B] [CharZero A] [CharZero B]
    (e : A ≃+* B) : A ≃ₗ[ℚ] B where
  toFun := e
  map_add' := e.map_add
  map_smul' q x := by
    simp only [Algebra.smul_def, map_mul, eq_ratCast, map_ratCast]
  invFun := e.symm
  left_inv := e.symm_apply_apply
  right_inv := e.apply_symm_apply

/-- `IsCMField F` transfers to `IsCMField (⊤ : IntermediateField F F)`. -/
lemma isCMField_top_self {F : Type*} [Field F] [NumberField F] (hCM : IsCMField F) :
    IsCMField (⊤ : IntermediateField F F) := by
  let e : (⊤ : IntermediateField F F) ≃+* F := (IntermediateField.topEquiv (F := F) (E := F)).toRingEquiv
  constructor
  · rw [NumberField.isTotallyComplex_iff]
    intro v
    have h1 := hCM.1.isComplex (v.comap e.symm.toRingHom)
    rcases h1 with ⟨φ, hφ_notReal, hφ_mk⟩
    refine ⟨φ.comp e.toRingHom, ?_, ?_⟩
    · intro hreal
      apply hφ_notReal
      rw [NumberField.ComplexEmbedding.isReal_iff] at hreal ⊢
      ext x
      have := RingHom.ext_iff.mp hreal (e.symm x)
      simpa [e] using this
    · have : NumberField.InfinitePlace.mk (φ.comp e.toRingHom) =
          (NumberField.InfinitePlace.mk φ).comap e.toRingHom := rfl
      rw [this, hφ_mk]
      ext x
      change v (e.symm (e x)) = v x
      rw [e.symm_apply_apply]
  · have hfin := hCM.2
    let eR : NumberField.maximalRealSubfield (⊤ : IntermediateField F F) ≃+*
        NumberField.maximalRealSubfield F :=
      { toFun := fun x => ⟨e x.1, by
          have hx := x.2
          rw [NumberField.mem_maximalRealSubfield_iff] at hx ⊢
          intro φ
          exact hx (φ.comp e.toRingHom)⟩
        invFun := fun y => ⟨e.symm y.1, by
          have hy := y.2
          rw [NumberField.mem_maximalRealSubfield_iff] at hy ⊢
          intro ψ
          exact hy (ψ.comp e.symm.toRingHom)⟩
        left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
        right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1)
        map_mul' := fun _ _ => Subtype.ext (map_mul e _ _)
        map_add' := fun _ _ => Subtype.ext (map_add e _ _) }
    have hcard : Module.finrank ℚ (⊤ : IntermediateField F F) = Module.finrank ℚ F :=
      (ringEquivToRatLinearEquiv e).finrank_eq
    have hcardR : Module.finrank ℚ (NumberField.maximalRealSubfield (⊤ : IntermediateField F F)) =
        Module.finrank ℚ (NumberField.maximalRealSubfield F) :=
      (ringEquivToRatLinearEquiv eR).finrank_eq
    have hm1 := Module.finrank_mul_finrank ℚ (NumberField.maximalRealSubfield (⊤ : IntermediateField F F))
      (⊤ : IntermediateField F F)
    have hm2 := Module.finrank_mul_finrank ℚ (NumberField.maximalRealSubfield F) F
    rw [hcard, hcardR] at hm1
    rw [hfin] at hm2
    have hpos : 0 < Module.finrank ℚ (NumberField.maximalRealSubfield F) := Module.finrank_pos
    nlinarith

/-- Completely split Galois fiber count (Proposition 4.3): in a finite Galois extension of
domains with Galois group `G`, any prime `p` with ramification index `1` and inertia degree `1`
has exactly `Nat.card G` primes lying above it (`Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn`). -/
theorem split_place_fiber_count_lemma
    {A : Type*} [CommRing A] [IsDomain A] (p : Ideal A) [p.IsPrime]
    (B : Type*) [CommRing B] [IsDomain B] [Algebra A B] [Module.Finite A B] [Module.Flat A B]
    (G : Type*) [Group G] [Finite G] [MulSemiringAction G B] [IsGaloisGroup G A B]
    (h_unram : Ideal.ramificationIdxIn p B = 1)
    (h_deg1 : Ideal.inertiaDegIn p B = 1) :
    (Ideal.primesOver p B).ncard = Nat.card G := by
  have h := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn p B G
  rw [h_unram, h_deg1, mul_one, mul_one] at h
  exact h

/-- The top intermediate field `⊤ : IntermediateField F F` is Galois over `F`. -/
lemma isGalois_top_self {F : Type*} [Field F] : IsGalois F (⊤ : IntermediateField F F) :=
  IsGalois.of_algEquiv (IntermediateField.topEquiv (F := F) (E := F)).symm

end BSDRankCM
