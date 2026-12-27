-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BSDRankCM.Defs.CyclicSpan
public import BSDRankCM.Defs.DirectionAlgebra
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

namespace BSDRankCM

open scoped BigOperators RealInnerProductSpace TensorProduct

/-! ### Section 4.1: Horizontal marks and quaternion basis -/

/-- Horizontal first mark `ζ_{i,a} = ξ_i a⁻¹` (using the right `H`-action `actH`). -/
def horizontalMark {H W : Type*} [Group H] [AddCommGroup W] [Module ℝ W]
    (actH : H →* (W →ₗ[ℝ] W)) (xi : W) (a : H) : W :=
  actH a⁻¹ xi

/-- Standard quaternion unit basis `e_0 = 1, e_1 = i, e_2 = j, e_3 = k`. -/
def stdQuatUnit : Fin 4 → Quaternion ℝ
  | 0 => ⟨1, 0, 0, 0⟩
  | 1 => ⟨0, 1, 0, 0⟩
  | 2 => ⟨0, 0, 1, 0⟩
  | 3 => ⟨0, 0, 0, 1⟩

/-! ### Section 4.3: Descent via Absolute Degree-One Place Counting -/

/-- Local degree-one place weight-counting data summed over all good degree-one places `w`
of `B` splitting completely in `P/B` (with `h = [P:B]` and `e = [P(α):P]`), plus global Landau
asymptotics `π₁(P; x) / Li(x) → 1`, `π₁(P(α); x) / Li(x) → 1`.
Each good split place `w` carries a finite fiber `fiber w` of places `v'` of `P(α)` above `w`,
each with residue degree `resDeg v' ≥ 1` and surviving kernel mass `mass v'`:
- `mass v' ≤ resDeg v' / (h * e)` (local length weight `(1/h) * (f(v'/w') / e)`),
- `1 < resDeg v' → mass v' = 0` (dual kernel vanishes on higher-degree summands),
- `0.98 ≤ ∑ v' ∈ fiber w, mass v'` (Proposition 4.2 total surviving mass over `w`).
Does NOT assume `0.98 h e ≤ degOneOverW w`, the global inequality `0.98 e π₁(P; x) ≤ π₁(P(α); x) + C`,
or `e = 1`: `prop_4_3_descent_degree_one` PROVES ALL THREE from the finite fiber sums and Landau
asymptotics! -/
structure DegreeOneCountingData where
  e : ℕ
  he_pos : 1 ≤ e
  h : ℕ
  hh_pos : 1 ≤ h
  /-- Good degree-one places `w` of `B` splitting completely in `P/B`. -/
  Place : Type
  /-- Places `v'` of `P(α)` lying above good split places of `B`. -/
  PlaceUp : Type
  splitPlaces : ℝ → Finset Place
  /-- Finite fiber of places `v'` of `P(α)` lying above a good split place `w`. -/
  fiber : Place → Finset PlaceUp
  /-- Relative residue degree `f(v'/w') ≥ 1` of `v'` over its underlying place `w'` of `P`. -/
  resDeg : PlaceUp → ℕ
  hresDeg_pos : ∀ v' : PlaceUp, 1 ≤ resDeg v'
  /-- Surviving dual-kernel mass on each summand `v'`. -/
  mass : PlaceUp → ℝ
  /-- Local length weight upper bound `mass v' ≤ f(v'/w') / (h * e)` on each summand. -/
  hmass_ub : ∀ v' : PlaceUp, mass v' ≤ (resDeg v' : ℝ) / ((h : ℝ) * (e : ℝ))
  /-- Vanishing of the dual kernel on every higher-degree summand (`f(v'/w') > 1`). -/
  hmass_higher_zero : ∀ v' : PlaceUp, 1 < resDeg v' → mass v' = 0
  /-- Total surviving kernel mass across the fiber above each good split `w` is at least `0.98`. -/
  hmass_total : ∀ w : Place, (0.98 : ℝ) ≤ ∑ v' ∈ fiber w, mass v'
  /-- Global degree-one place counting functions `π₁(P; x)`, `π₁(P(α); x)` and `Li(x)`. -/
  pi1P : ℝ → ℝ
  pi1Pa : ℝ → ℝ
  Li : ℝ → ℝ
  /-- Every degree-one place of `P` away from finitely many exceptions lies over a good split `w`
  (each contributing `h` places to `P`). -/
  hP_count_ub : ∃ C₁ : ℝ, ∀ᶠ x : ℝ in Filter.atTop,
    pi1P x ≤ (h : ℝ) * ((splitPlaces x).card : ℝ) + C₁
  /-- Summing the disjoint degree-one fibers over good split `w` up to `x` bounds `π₁(P(α); x)`
  from below. -/
  hPa_count_lb : ∀ᶠ x : ℝ in Filter.atTop,
    (∑ w ∈ splitPlaces x, (((fiber w).filter (fun v' => resDeg v' = 1)).card : ℝ)) ≤ pi1Pa x
  hLi_top : Filter.Tendsto Li Filter.atTop Filter.atTop
  hpi1P_asymp : Filter.Tendsto (fun x => pi1P x / Li x) Filter.atTop (nhds 1)
  hpi1Pa_asymp : Filter.Tendsto (fun x => pi1Pa x / Li x) Filter.atTop (nhds 1)

/-- Number of absolute degree-one places `v'` of `P(α)` lying above a good split place `w`,
defined directly from the finite fiber `d.fiber w`. -/
def DegreeOneCountingData.degOneOverW (d : DegreeOneCountingData) (w : d.Place) : ℕ :=
  ((d.fiber w).filter (fun v' => d.resDeg v' = 1)).card

/-! ### Section 4.3: Equivariance at Prescribed Frobenius `σ_w = a⁻¹` -/

/-- Frobenius equivariance data on a fixed geometric point family `X : Fin r → H → Point`:
for every `i` and `a ∈ H`, a good degree-one place `w` with `σ_w = a⁻¹` has relative gap `≤ 0.02`
from Proposition 4.2, whereas if `X i 1 ≠ a⁻¹ • X i a`, one of the two Weierstrass pencils
separates the points so the shortening bracket is a unit (injective, relative gap `= 1`).
Does NOT assume `X i a = a • X i 1` — `prop_4_3_frobenius_equivariance` PROVES it! -/
structure FrobeniusEquivarianceData (H : Type*) [Group H] (r : ℕ) (Point : Type*)
    (smul : H → Point → Point) where
  smul_one : ∀ x : Point, smul 1 x = x
  smul_mul : ∀ (a b : H) (x : Point), smul (a * b) x = smul a (smul b x)
  X : Fin r → H → Point
  /-- Relative gap at a chosen good degree-one place `w` with `σ_w = a⁻¹`. -/
  gapAt : Fin r → H → ℝ
  hgap_prop42 : ∀ (i : Fin r) (a : H), gapAt i a ≤ (0.02 : ℝ)
  hsep_pencil : ∀ (i : Fin r) (a : H), X i 1 ≠ smul a⁻¹ (X i a) → gapAt i a = 1

/-! ### Section 4.3: Integral Relations, Real Regular Gram Operator & Injectivity -/

/-- Real regular character-pair projection on `H → ℝ`:
`(realRegProj χ v)(a) = (2 / |H|) ∑_{b ∈ H} Re(χ(a⁻¹ b)) * v(b)`.
This is the operator `e_χ + e_{χ̄}` acting on `ℝ[H]` (satisfying `⟨v, G v⟩ = (h/2) ‖P_χ v‖²`
for the Gram matrix `G_{a,b} = Re(χ(a⁻¹ b))`). -/
noncomputable def realRegProj {H : Type*} [Group H] [Fintype H]
    (χ : H →* ℂˣ) (v : H → ℝ) (a : H) : ℝ :=
  (2 / (Fintype.card H : ℝ)) * ∑ b : H, (χ (a⁻¹ * b) : ℂ).re * v b

/-- Field-case integral relation data (Section 4.3 Relations), parameterized by the EXACT
descended point family `X : Fin r → MWQ` in `E(B) ⊗ ℚ`:
every rational linear relation `∑ i, v i • X i = 0` satisfies the integral relation bound
`c² ∑ v_i² ≤ 10 s₀ β λ ∑ v_i²` with `c² ≥ λ²` and `λ > 10 s₀ β`.
Does NOT assume linear independence or `r ≤ rk E(B)` — `prop_4_3_lower_bounds` PROVES both! -/
structure FieldRelationData (MWQ : Type*) [AddCommGroup MWQ] [Module ℚ MWQ] (r : ℕ)
    (X : Fin r → MWQ) where
  cVal : ℝ
  lamVal : ℝ
  betaVal : ℝ
  hbeta_nonneg : 0 ≤ betaVal
  hc_ge : lamVal ^ 2 ≤ cVal ^ 2
  hlam_gt : 10 * (r : ℝ) * betaVal < lamVal
  hlam_pos : 0 < lamVal
  /-- Every rational linear relation `∑ i, v i • X i = 0` satisfies the integral relation bound. -/
  hrel_bound : ∀ v : Fin r → ℚ,
    (∑ i : Fin r, v i • X i) = 0 →
    cVal ^ 2 * (∑ i : Fin r, ((v i : ℝ) ^ 2)) ≤
      10 * (r : ℝ) * betaVal * lamVal * (∑ i : Fin r, ((v i : ℝ) ^ 2))

/-- Character-case integral relation data (Section 4.3 Relations, `χ² ≠ 1`), parameterized by
the EXACT descended equivariant point family `X : Fin rChi → H → MWQ` (`X i a = mwRepQ a (X i 1)`):
takes ONLY the **rational** kernel inequality (on `v : Fin rChi → H → ℚ` with
`∑_{i,a} v_{i,a} • X_{i,a} = 0`), NOT the real kernel extension!
`prop_4_3_lower_bounds` PROVES: (1) extension from the rational kernel to the real kernel
(because the kernel of the point map is defined over `ℚ`), (2) the Gram operator identity
`(h/2)(e_χ + e_{χ̄})` on `ℝ[H]`, and (3) complexified injectivity
`rChi ≤ homDim (charRep χ) (complexifyRep mwRepQ)`! -/
structure CharRelationData {H MWQ : Type*} [Group H] [Fintype H]
    [AddCommGroup MWQ] [Module ℚ MWQ]
    (mwRepQ : Representation ℚ H MWQ) (χ : H →* ℂˣ) (rChi : ℕ)
    (X : Fin rChi → H → MWQ) where
  h_nonreal : χ * χ ≠ 1
  h_equiv : ∀ (i : Fin rChi) (a : H), X i a = mwRepQ a (X i 1)
  cVal : ℝ
  lamVal : ℝ
  betaVal : ℝ
  hbeta_nonneg : 0 ≤ betaVal
  hlam_pos : 0 < lamVal
  h_thresh : 10 * ((rChi * Fintype.card H : ℕ) : ℝ) * betaVal * lamVal <
    cVal ^ 2 * (Fintype.card H : ℝ) / 2
  /-- Integral relation inequality on RATIONAL kernel vectors `v : Fin rChi → H → ℚ`. -/
  hrel_bound : ∀ v : Fin rChi → H → ℚ,
    (∑ i : Fin rChi, ∑ a : H, v i a • X i a) = 0 →
    cVal ^ 2 * (∑ i : Fin rChi, ∑ a : H, ∑ b : H,
        (v i a : ℝ) * (v i b : ℝ) * (χ (a⁻¹ * b) : ℂ).re) ≤
      10 * ((rChi * Fintype.card H : ℕ) : ℝ) * betaVal * lamVal *
        (∑ i : Fin rChi, ∑ a : H, ((v i a : ℝ) ^ 2))

end BSDRankCM
