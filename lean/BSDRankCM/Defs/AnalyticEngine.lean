-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.Quaternion
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

namespace BSDRankCM

open scoped BigOperators

/-! ### Section 2.1: Functional equation order equality & split-CM evenness -/

/-- Abstract completed L-function reflection data at `s = 1`:
for a pair of meromorphic/entire functions with integer vanishing orders `r_χ, r_{χ̄}`
linked by `Λ_χ(s) = ε_χ Λ_{χ̄}(2 - s)` with `|ε_χ| = 1` and nonvanishing archimedean factor at `1`,
represented concretely via local power-series leading terms `c_χ * (s - 1)^r_χ` near `s = 1`. -/
structure FunctionalEqOrderData where
  rChi : ℕ
  rConj : ℕ
  eps : ℂ
  heps_norm : ‖eps‖ = 1
  leadChi : ℂ
  leadConj : ℂ
  hleadChi_ne : leadChi ≠ 0
  hleadConj_ne : leadConj ≠ 0
  /-- Leading-term comparison from `Λ_χ(1 + z) = ε_χ Λ_{χ̄}(1 - z)` for all small `z`:
  `leadChi * z^rChi = eps * leadConj * (-z)^rConj + o(|z|^{min rChi rConj})`, stated directly
  via equality of the asymptotic leading monomials on `z ∈ (0, 1)`. -/
  h_refl_match :
    ∃ (rem : ℝ → ℂ),
      (∀ᶠ x : ℝ in nhdsWithin 0 (Set.Ioi 0),
        leadChi * (x : ℂ) ^ rChi - eps * leadConj * ((-x : ℝ) : ℂ) ^ rConj = rem x) ∧
      Filter.Tendsto (fun x : ℝ => ‖rem x‖ / x ^ (min rChi rConj))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)

/-! ### Section 2.2: Symmetric square trace & second trace moment subgroup exclusion -/

/-- Explicit `3 × 3` symmetric square matrix `Sym² U` of a `2 × 2` complex matrix `U`,
acting on the basis `(e₁², e₁ e₂, e₂²)` of `Sym²(ℂ²)`. -/
def sym2Matrix (U : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let a := U 0 0
  let b := U 0 1
  let c := U 1 0
  let d := U 1 1
  !![a * a, a * b, b * b;
     2 * a * c, a * d + b * c, 2 * b * d;
     c * c, c * d, d * d]

/-- Unit quaternion group `Sp(1) = {q ∈ ℍ : |q|² = 1}`. -/
def IsUnitQuat (q : Quaternion ℝ) : Prop := q.normSq = 1

/-- Connected unit circle `U(1) = {a + b i ∈ Sp(1)}`. -/
def InUnitCircle (q : Quaternion ℝ) : Prop :=
  IsUnitQuat q ∧ q.imJ = 0 ∧ q.imK = 0

/-- Off-identity coset `j · U(1) = {c j + d k ∈ Sp(1)}`. -/
def InOffCircleCoset (q : Quaternion ℝ) : Prop :=
  IsUnitQuat q ∧ q.re = 0 ∧ q.imI = 0

/-- Normalizer `N(U(1)) = U(1) ∪ j · U(1) ⊂ Sp(1)`. -/
def InCircleNormalizer (q : Quaternion ℝ) : Prop :=
  InUnitCircle q ∨ InOffCircleCoset q

/-- Second trace moment `c₂` on `U(1)`: `(2π)⁻¹ ∫₀^{2π} (2 cos θ)² dθ` (equals `2`). -/
noncomputable def c2UnitCircle : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), (2 * Real.cos θ) ^ 2

/-- Second trace moment `c₂` on `Sp(1) ≅ SU(2)` via Weyl integration:
`(2/π) ∫₀^π (2 cos θ)² sin² θ dθ` (equals `1`). -/
noncomputable def c2Sp1 : ℝ :=
  (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, (2 * Real.cos θ) ^ 2 * (Real.sin θ) ^ 2

/-- Second trace moment `c₂` on the full circle normalizer `N(U(1)) = U(1) ∪ j·U(1)`:
equal Haar mass `1/2` on `U(1)` (moment `2`) and `1/2` on `j·U(1)` (identically trace `0`),
giving `c₂(N(U(1))) = 1`! Hence in Lemma 2.2 the nonzero-trace fibre lifts must FIRST force
containment inside `U(1)` before `c₂(U(1)) = 2 ≠ 1` yields a contradiction. -/
noncomputable def c2CircleNormalizer : ℝ :=
  (1 / 2 : ℝ) * c2UnitCircle + (1 / 2 : ℝ) * 0

/-! ### Section 2.3: Character-weighted returns & signed rectangles -/

/-- Second difference of `T : ℝ → ℂ` over intervals `I = (a, b)` and `I' = (c', d')`:
`T(d' - a) - T(c' - a) - T(d' - b) + T(c' - b)`. -/
def rectDiff (T : ℝ → ℂ) (a b c' d' : ℝ) : ℂ :=
  T (d' - a) - T (c' - a) - T (d' - b) + T (c' - b)

/-- Finite-group model of the character-weighted return integral (Equation `(2.2)` / `eq:angularreturn`):
given a finite group `K`, subgroup `J ≤ K` of index `n`, `π : J →* H`, `γ : J →* ℂˣ`
(encoding a unitary representation of `J` via its `2 × 2` trace `2 Re γ` or complex character),
and `U_χ(k) = 1_J(k) · χ(π k) · γ(k)`, the `k`-average of `star(U_χ k) * U_χ (k * C)` is
`n⁻¹ · 1_J(C) · χ(π C) · γ(C)`. -/
noncomputable def returnMatrixEntry {K H : Type*} [Group K] [Group H]
    (J : Subgroup K) [DecidablePred (· ∈ J)]
    (π : J →* H) (χ : H →* ℂˣ) (γ : J →* Matrix (Fin 2) (Fin 2) ℂ)
    (k : K) : Matrix (Fin 2) (Fin 2) ℂ :=
  if hk : k ∈ J then ((χ (π ⟨k, hk⟩) : ℂ)) • γ ⟨k, hk⟩ else 0

/-- Exact `k`-averaged trace `|K|⁻¹ ∑_{k ∈ K} tr(U_χ(k)^* U_χ(k C))` (Equation `eq:angularreturn`). -/
noncomputable def returnTraceAvg {K H : Type*} [Group K] [Fintype K] [Group H]
    (J : Subgroup K) [DecidablePred (· ∈ J)]
    (π : J →* H) (χ : H →* ℂˣ) (γ : J →* Matrix (Fin 2) (Fin 2) ℂ)
    (C : K) : ℂ :=
  ((Fintype.card K : ℂ))⁻¹ *
    ∑ k : K, Matrix.trace ((returnMatrixEntry J π χ γ k).conjTranspose *
      returnMatrixEntry J π χ γ (k * C))

/-- Signed prime-power cycle coefficient `c_{χ,p,j}` (Equation `eq:twistedcycles`):
summed over places `w | p` whose residue degree `f_w` divides `j`, with `f_w` starts per place,
trace `2 cos((j / f_w) θ_w)`, and character power `χ(σ_w)^{j / f_w}`. -/
noncomputable def twistedCycleCoeff {H WPlace : Type*} [Group H] [Fintype WPlace]
    (χ : H →* ℂˣ) (fDeg : WPlace → ℕ) (theta : WPlace → ℝ) (sigma : WPlace → H)
    (j : ℕ) : ℂ :=
  ∑ w : WPlace,
    if fDeg w ∣ j then
      ((2 * (fDeg w : ℝ) * Real.cos (((j / fDeg w : ℕ) : ℝ) * theta w) : ℝ) : ℂ) *
        ((χ (sigma w) : ℂ) ^ (j / fDeg w))
    else 0

/-! ### Section 2.4: Upper rank comparison integer-`λ` gain factor -/

/-- Gain factor `A_λ = (λ / 2) * (exp(2 / λ) - 1)` in Proposition 2.4 (positive integer `λ`). -/
noncomputable def upperGainFactor (lam : ℕ) : ℝ :=
  ((lam : ℝ) / 2) * (Real.exp (2 / (lam : ℝ)) - 1)

/-- The integer-`λ` analytic upper comparison inequality derived in Proposition 2.4
for a field problem `(A, Y)` with Mordell-Weil rank `m` and analytic order `r_Y`. -/
def SatisfiesUpperGainBound (m : ℕ) (rY : ℤ) : Prop :=
  ∀ lam : ℕ, 0 < lam →
    2 * (m : ℝ) * Real.exp (-(m : ℝ) / (lam : ℝ)) ≤
      (m : ℝ) * upperGainFactor lam + (rY : ℝ)

/-- Four-pair signed-rectangle profile correlation `Q_Y(L₀, p_*)` for the two-interval profile
`(1_I + p_*⁻¹ 1_{I - 2 log p_*}) / L₀` with `I = (0, L₀)` and shifted interval
`I' = (-2 log p_*, L₀ - 2 log p_*)`, evaluated via `rectDiff T` on all four pairs. -/
noncomputable def fourPairProfileQ (T : ℝ → ℂ) (L₀ pStar : ℝ) : ℝ :=
  let shift := 2 * Real.log pStar
  ((rectDiff T 0 L₀ 0 L₀).re +
   pStar⁻¹ * (rectDiff T 0 L₀ (-shift) (L₀ - shift)).re +
   pStar⁻¹ * (rectDiff T (-shift) (L₀ - shift) 0 L₀).re +
   pStar⁻¹ ^ 2 * (rectDiff T (-shift) (L₀ - shift) (-shift) (L₀ - shift)).re) / L₀ ^ 2

/-- Finite-parameter comparison and signed-rectangle averaging inputs to Proposition 2.4
(Chandler §6.8 equation `(6.3)` + Proposition 2.3 Laplace/Hadamard expansion `T(x)`).
Does NOT assume `SatisfiesUpperGainBound m rY` or `m ≤ rY`: Proposition 2.4 PROVES
both the four-pair rectangle asymptotic `Q_Y(L₀, p_*) → rY`, `SatisfiesUpperGainBound m rY`,
and the positive-integer `λ → ∞` limit `(m : ℤ) ≤ rY`! -/
structure UpperComparisonProfileData (m : ℕ) (rY : ℤ) where
  /-- Primitively regularized Laplace primitive `T(x)` from Proposition 2.3. -/
  T : ℝ → ℂ
  cConst : ℂ
  errBound : ℝ
  herrBound_nonneg : 0 ≤ errBound
  hT_expand : ∀ x : ℝ,
    ‖T x - ((((rY : ℝ) / 2 : ℝ) : ℂ) * (x : ℂ) ^ 2 +
      ((cConst.re : ℝ) : ℂ) * ((|x| : ℝ) : ℂ) +
      Complex.I * ((cConst.im : ℝ) : ℂ) * (x : ℂ))‖ ≤ errBound
  /-- For each fixed positive integer `λ`, sequences of band lengths `L₀ k → ∞`,
  split primes `p_* k → ∞`, and error terms `o(1)` satisfying the Chandler §6.8 gain
  inequality after letting the update count `N → ∞`. -/
  L0 : ℕ → ℕ → ℝ
  pStar : ℕ → ℕ → ℝ
  errLeft : ℕ → ℕ → ℝ
  errRight : ℕ → ℕ → ℝ
  hL0_pos : ∀ lam k, 0 < lam → 1 ≤ L0 lam k
  hpStar_gt : ∀ lam k, 0 < lam → 1 < pStar lam k
  hL0_top : ∀ lam, 0 < lam → Filter.Tendsto (L0 lam) Filter.atTop Filter.atTop
  hpStar_inv_zero : ∀ lam, 0 < lam → Filter.Tendsto (fun k => (pStar lam k)⁻¹) Filter.atTop (nhds 0)
  herrLeft_zero : ∀ lam, 0 < lam → Filter.Tendsto (errLeft lam) Filter.atTop (nhds 0)
  herrRight_zero : ∀ lam, 0 < lam → Filter.Tendsto (errRight lam) Filter.atTop (nhds 0)
  hgain_profile : ∀ (lam k : ℕ), 0 < lam →
    2 * (m : ℝ) * Real.exp (-(m : ℝ) / (lam : ℝ)) * (1 + (pStar lam k)⁻¹) - errLeft lam k ≤
      (m : ℝ) * upperGainFactor lam + fourPairProfileQ T (L0 lam k) (pStar lam k) + errRight lam k

end BSDRankCM
