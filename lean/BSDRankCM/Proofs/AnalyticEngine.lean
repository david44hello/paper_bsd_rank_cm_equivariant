-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BSDRankCM.Defs.AnalyticEngine
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section

namespace BSDRankCM

open scoped BigOperators
open Filter Topology

/-! ### Section 2.1: Functional equation order equality & split-CM evenness -/

theorem functionalEq_rChi_eq_rConj (d : FunctionalEqOrderData) : d.rChi = d.rConj := by
  rcases d.h_refl_match with ⟨rem, hrem_eq, hrem_tendsto⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmin : min d.rChi d.rConj = d.rChi := min_eq_left (le_of_lt hlt)
    have hrem0 : Tendsto (fun x : ℝ => ‖rem x‖ / x ^ d.rChi) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa [hmin] using hrem_tendsto
    have hdiff_pos : 0 < d.rConj - d.rChi := Nat.sub_pos_of_lt hlt
    have hpow_zero : Tendsto (fun x : ℝ => (x : ℂ) ^ (d.rConj - d.rChi))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have h1 : Tendsto (fun x : ℝ => (x : ℂ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 : ℂ)) :=
        (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
      simpa [zero_pow (Nat.ne_of_gt hdiff_pos)] using h1.pow (d.rConj - d.rChi)
    have hlim : Tendsto (fun x : ℝ =>
        ‖d.leadChi - d.eps * d.leadConj * ((-1 : ℂ) ^ d.rConj) * (x : ℂ) ^ (d.rConj - d.rChi)‖)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ‖d.leadChi‖) := by
      have hsub : Tendsto (fun x : ℝ =>
          d.leadChi - d.eps * d.leadConj * ((-1 : ℂ) ^ d.rConj) * (x : ℂ) ^ (d.rConj - d.rChi))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (d.leadChi - d.eps * d.leadConj * ((-1 : ℂ) ^ d.rConj) * 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.mul hpow_zero)
      simpa using hsub.norm
    have hev : (fun x : ℝ => ‖rem x‖ / x ^ d.rChi) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
        (fun x : ℝ =>
          ‖d.leadChi - d.eps * d.leadConj * ((-1 : ℂ) ^ d.rConj) * (x : ℂ) ^ (d.rConj - d.rChi)‖) := by
      filter_upwards [hrem_eq, self_mem_nhdsWithin] with x hx hxpos
      have hxpos' : (0 : ℝ) < x := hxpos
      have hxne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hxpos')
      have hxpow_pos : (0 : ℝ) < x ^ d.rChi := pow_pos hxpos' d.rChi
      have hsplit : (x : ℂ) ^ d.rConj = (x : ℂ) ^ d.rChi * (x : ℂ) ^ (d.rConj - d.rChi) := by
        rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
      have hneg : ((-x : ℝ) : ℂ) ^ d.rConj = (-1 : ℂ) ^ d.rConj * (x : ℂ) ^ d.rConj := by
        rw [Complex.ofReal_neg, neg_eq_neg_one_mul, mul_pow]
      have hfactor : rem x = (x : ℂ) ^ d.rChi *
          (d.leadChi - d.eps * d.leadConj * ((-1 : ℂ) ^ d.rConj) * (x : ℂ) ^ (d.rConj - d.rChi)) := by
        rw [← hx, hneg, hsplit]
        ring
      rw [hfactor, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hxpos')]
      field_simp [ne_of_gt hxpow_pos]
    have hnorm0 : ‖d.leadChi‖ = 0 := tendsto_nhds_unique (hrem0.congr' hev) hlim |>.symm
    exact d.hleadChi_ne (norm_eq_zero.mp hnorm0)
  · have hmin : min d.rChi d.rConj = d.rConj := min_eq_right (le_of_lt hgt)
    have hrem0 : Tendsto (fun x : ℝ => ‖rem x‖ / x ^ d.rConj) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa [hmin] using hrem_tendsto
    have hdiff_pos : 0 < d.rChi - d.rConj := Nat.sub_pos_of_lt hgt
    have hpow_zero : Tendsto (fun x : ℝ => (x : ℂ) ^ (d.rChi - d.rConj))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have h1 : Tendsto (fun x : ℝ => (x : ℂ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 : ℂ)) :=
        (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
      simpa [zero_pow (Nat.ne_of_gt hdiff_pos)] using h1.pow (d.rChi - d.rConj)
    have hlim : Tendsto (fun x : ℝ =>
        ‖d.leadChi * (x : ℂ) ^ (d.rChi - d.rConj) - d.eps * d.leadConj * ((-1 : ℂ) ^ d.rConj)‖)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ‖d.leadConj‖) := by
      have hsub : Tendsto (fun x : ℝ =>
          d.leadChi * (x : ℂ) ^ (d.rChi - d.rConj) - d.eps * d.leadConj * ((-1 : ℂ) ^ d.rConj))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (d.leadChi * 0 - d.eps * d.leadConj * ((-1 : ℂ) ^ d.rConj))) :=
        (tendsto_const_nhds.mul hpow_zero).sub tendsto_const_nhds
      simpa [d.heps_norm] using hsub.norm
    have hev : (fun x : ℝ => ‖rem x‖ / x ^ d.rConj) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
        (fun x : ℝ =>
          ‖d.leadChi * (x : ℂ) ^ (d.rChi - d.rConj) - d.eps * d.leadConj * ((-1 : ℂ) ^ d.rConj)‖) := by
      filter_upwards [hrem_eq, self_mem_nhdsWithin] with x hx hxpos
      have hxpos' : (0 : ℝ) < x := hxpos
      have hxpow_pos : (0 : ℝ) < x ^ d.rConj := pow_pos hxpos' d.rConj
      have hsplit : (x : ℂ) ^ d.rChi = (x : ℂ) ^ d.rConj * (x : ℂ) ^ (d.rChi - d.rConj) := by
        rw [← pow_add, Nat.add_sub_of_le (le_of_lt hgt)]
      have hneg : ((-x : ℝ) : ℂ) ^ d.rConj = (-1 : ℂ) ^ d.rConj * (x : ℂ) ^ d.rConj := by
        rw [Complex.ofReal_neg, neg_eq_neg_one_mul, mul_pow]
      have hfactor : rem x = (x : ℂ) ^ d.rConj *
          (d.leadChi * (x : ℂ) ^ (d.rChi - d.rConj) - d.eps * d.leadConj * ((-1 : ℂ) ^ d.rConj)) := by
        rw [← hx, hneg, hsplit]
        ring
      rw [hfactor, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hxpos')]
      field_simp [ne_of_gt hxpow_pos]
    have hnorm0 : ‖d.leadConj‖ = 0 := tendsto_nhds_unique (hrem0.congr' hev) hlim |>.symm
    exact d.hleadConj_ne (norm_eq_zero.mp hnorm0)

theorem functionalEq_even_sum (d : FunctionalEqOrderData) : Even (d.rChi + d.rConj) := by
  exact ⟨d.rChi, by rw [functionalEq_rChi_eq_rConj d]⟩

/-! ### Section 2.2: Symmetric square trace & second trace moment subgroup exclusion -/

private lemma c2UnitCircle_eq_two : c2UnitCircle = 2 := by
  unfold c2UnitCircle
  have hderiv : ∀ θ : ℝ, HasDerivAt (fun t : ℝ => 2 * t + Real.sin (2 * t))
      ((2 * Real.cos θ) ^ 2) θ := by
    intro θ
    have h1 : HasDerivAt (fun t : ℝ => 2 * t) 2 θ := by
      simpa using (hasDerivAt_id θ).const_mul (2 : ℝ)
    have h2 : HasDerivAt (fun t : ℝ => Real.sin (2 * t)) (Real.cos (2 * θ) * 2) θ := by
      have hm : HasDerivAt (fun t : ℝ => 2 * t) 2 θ := by
        simpa using (hasDerivAt_id θ).const_mul (2 : ℝ)
      exact hm.sin
    convert h1.add h2 using 1
    rw [Real.cos_two_mul]
    ring
  have hint : ∫ θ in (0 : ℝ)..(2 * Real.pi), (2 * Real.cos θ) ^ 2 =
      (2 * (2 * Real.pi) + Real.sin (2 * (2 * Real.pi))) - (2 * 0 + Real.sin (2 * 0)) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hderiv θ) ?_
    exact ((Real.continuous_cos.const_mul 2).pow 2).intervalIntegrable _ _
  rw [hint]
  have hsin4 : Real.sin (2 * (2 * Real.pi)) = 0 := by
    have : 2 * (2 * Real.pi) = (4 : ℤ) * Real.pi := by push_cast; ring
    rw [this, Real.sin_int_mul_pi]
  rw [hsin4, mul_zero, Real.sin_zero]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  ring

private lemma c2Sp1_eq_one : c2Sp1 = 1 := by
  unfold c2Sp1
  have hderiv : ∀ θ : ℝ, HasDerivAt (fun t : ℝ => t / 2 - Real.sin (4 * t) / 8)
      ((2 * Real.cos θ) ^ 2 * (Real.sin θ) ^ 2) θ := by
    intro θ
    have h1 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) θ := by
      simpa using (hasDerivAt_id θ).div_const (2 : ℝ)
    have h2 : HasDerivAt (fun t : ℝ => Real.sin (4 * t) / 8)
        ((Real.cos (4 * θ) * 4) / 8) θ := by
      have hs : HasDerivAt (fun t : ℝ => Real.sin (4 * t)) (Real.cos (4 * θ) * 4) θ := by
        have hm : HasDerivAt (fun t : ℝ => 4 * t) 4 θ := by
          simpa using (hasDerivAt_id θ).const_mul (4 : ℝ)
        exact hm.sin
      exact hs.div_const (8 : ℝ)
    convert h1.sub h2 using 1
    have h4 : Real.cos (4 * θ) = 2 * (Real.cos (2 * θ)) ^ 2 - 1 := by
      have : 4 * θ = 2 * (2 * θ) := by ring
      rw [this, Real.cos_two_mul]
    rw [h4, Real.cos_two_mul]
    have hsc := Real.sin_sq_add_cos_sq θ
    linear_combination (4 * (Real.cos θ) ^ 2) * hsc
  have hint : ∫ θ in (0 : ℝ)..Real.pi, (2 * Real.cos θ) ^ 2 * (Real.sin θ) ^ 2 =
      (Real.pi / 2 - Real.sin (4 * Real.pi) / 8) - (0 / 2 - Real.sin (4 * 0) / 8) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hderiv θ) ?_
    exact (((Real.continuous_cos.const_mul 2).pow 2).mul (Real.continuous_sin.pow 2)).intervalIntegrable _ _
  rw [hint]
  have hsin4 : Real.sin (4 * Real.pi) = 0 := by
    have : 4 * Real.pi = (4 : ℤ) * Real.pi := by push_cast; ring
    rw [this, Real.sin_int_mul_pi]
  rw [hsin4, mul_zero, Real.sin_zero]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  ring

theorem lemma_2_2_proof :
    (∀ U : Matrix (Fin 2) (Fin 2) ℂ, Matrix.det U = 1 →
      (Matrix.trace U) ^ 2 = 1 + Matrix.trace (sym2Matrix U)) ∧
    (c2Sp1 = 1 ∧ c2UnitCircle = 2 ∧ c2CircleNormalizer = 1) ∧
    (∀ q : Quaternion ℝ, InOffCircleCoset q → q.re = 0) ∧
    (∀ q : Quaternion ℝ, InCircleNormalizer q → q.re ≠ 0 → InUnitCircle q) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro U hdet
    rw [Matrix.det_fin_two] at hdet
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Fin.sum_univ_three, sym2Matrix,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.cons_val]
    linear_combination hdet
  · refine ⟨c2Sp1_eq_one, c2UnitCircle_eq_two, ?_⟩
    unfold c2CircleNormalizer
    rw [c2UnitCircle_eq_two]
    norm_num
  · intro q h
    exact h.2.1
  · intro q h hne
    exact h.resolve_right (fun hoff => hne hoff.2.1)

/-! ### Section 2.3: Character-weighted returns & signed rectangles -/

private lemma abs_rect_diff_bound (a b c' d' : ℝ) (hab : a ≤ b) (hcd : c' ≤ d') :
    |(|d' - a| - |c' - a| - |d' - b| + |c' - b|)| ≤ 2 * min (b - a) (d' - c') := by
  rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
  refine le_min ?_ ?_
  · have h1 : |d' - a| - |c' - a| - |d' - b| + |c' - b| =
        (|d' - a| - |d' - b|) - (|c' - a| - |c' - b|) := by ring
    rw [h1]
    have htri := abs_sub (|d' - a| - |d' - b|) (|c' - a| - |c' - b|)
    have hd : |(|d' - a| - |d' - b|)| ≤ |(d' - a) - (d' - b)| := abs_abs_sub_abs_le_abs_sub _ _
    have hc : |(|c' - a| - |c' - b|)| ≤ |(c' - a) - (c' - b)| := abs_abs_sub_abs_le_abs_sub _ _
    have hab' : |(d' - a) - (d' - b)| = b - a := by
      have : (d' - a) - (d' - b) = b - a := by ring
      rw [this, abs_of_nonneg (sub_nonneg.mpr hab)]
    have hab'' : |(c' - a) - (c' - b)| = b - a := by
      have : (c' - a) - (c' - b) = b - a := by ring
      rw [this, abs_of_nonneg (sub_nonneg.mpr hab)]
    linarith
  · have h1 : |d' - a| - |c' - a| - |d' - b| + |c' - b| =
        (|d' - a| - |c' - a|) - (|d' - b| - |c' - b|) := by ring
    rw [h1]
    have htri := abs_sub (|d' - a| - |c' - a|) (|d' - b| - |c' - b|)
    have ha : |(|d' - a| - |c' - a|)| ≤ |(d' - a) - (c' - a)| := abs_abs_sub_abs_le_abs_sub _ _
    have hb : |(|d' - b| - |c' - b|)| ≤ |(d' - b) - (c' - b)| := abs_abs_sub_abs_le_abs_sub _ _
    have hcd' : |(d' - a) - (c' - a)| = d' - c' := by
      have : (d' - a) - (c' - a) = d' - c' := by ring
      rw [this, abs_of_nonneg (sub_nonneg.mpr hcd)]
    have hcd'' : |(d' - b) - (c' - b)| = d' - c' := by
      have : (d' - b) - (c' - b) = d' - c' := by ring
      rw [this, abs_of_nonneg (sub_nonneg.mpr hcd)]
    linarith

theorem prop_2_3_proof :
    (∀ {K H : Type} [Group K] [Fintype K] [Group H]
      (J : Subgroup K) [DecidablePred (· ∈ J)]
      (π : J →* H) (χ : H →* ℂˣ) (γ : J →* Matrix (Fin 2) (Fin 2) ℂ),
      (∀ h : H, star (χ h : ℂ) * (χ h : ℂ) = 1) →
      (∀ k : J, (γ k).conjTranspose * γ k = 1) →
      ∀ (C : K),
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
        4 * (n : ℝ) * L * (Real.log p / (Real.sqrt p - 1))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro K H _ _ _ J _ π χ γ hunit_chi hunit_gam C
    unfold returnTraceAvg
    by_cases hC : C ∈ J
    · simp only [hC, ↓reduceDIte]
      have hterm : ∀ k : K,
          Matrix.trace ((returnMatrixEntry J π χ γ k).conjTranspose *
            returnMatrixEntry J π χ γ (k * C)) =
          if k ∈ J then (χ (π ⟨C, hC⟩) : ℂ) * Matrix.trace (γ ⟨C, hC⟩) else 0 := by
        intro k
        by_cases hk : k ∈ J
        · have hkC : k * C ∈ J := J.mul_mem hk hC
          simp only [returnMatrixEntry, hk, hkC, ↓reduceDIte, ↓reduceIte]
          have hsub : (⟨k * C, hkC⟩ : J) = ⟨k, hk⟩ * ⟨C, hC⟩ := rfl
          rw [hsub, map_mul, map_mul, map_mul, Units.val_mul]
          rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
          rw [← Matrix.mul_assoc, hunit_gam ⟨k, hk⟩, Matrix.one_mul]
          have hsc : star (χ (π ⟨k, hk⟩) : ℂ) * ((χ (π ⟨k, hk⟩) : ℂ) * (χ (π ⟨C, hC⟩) : ℂ)) =
              (χ (π ⟨C, hC⟩) : ℂ) := by
            rw [← mul_assoc, hunit_chi (π ⟨k, hk⟩), one_mul]
          rw [hsc, Matrix.trace_smul, smul_eq_mul]
        · simp only [returnMatrixEntry, hk, ↓reduceDIte, ↓reduceIte, Matrix.conjTranspose_zero,
            Matrix.zero_mul, Matrix.trace_zero]
      simp_rw [hterm]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      have hcardJ : (Finset.filter (fun k : K => k ∈ J) Finset.univ).card = Fintype.card J := by
        rw [← Fintype.card_subtype]
      rw [hcardJ]
      have hmul : J.index * Fintype.card J = Fintype.card K := by
        simpa [Nat.card_eq_fintype_card] using Subgroup.index_mul_card J
      have hcardJ_ne : (Fintype.card J : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have hidx_ne : (J.index : ℂ) ≠ 0 := by
        have hpos : 0 < J.index := by
          by_contra h0
          have h0' : J.index = 0 := Nat.eq_zero_of_not_pos h0
          rw [h0', zero_mul] at hmul
          exact Fintype.card_ne_zero hmul.symm
        exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
      have hcardK : (Fintype.card K : ℂ) = (J.index : ℂ) * (Fintype.card J : ℂ) := by
        exact_mod_cast hmul.symm
      rw [hcardK]
      field_simp [hcardJ_ne, hidx_ne]
    · simp only [hC, ↓reduceDIte]
      have hzero : ∀ k : K,
          Matrix.trace ((returnMatrixEntry J π χ γ k).conjTranspose *
            returnMatrixEntry J π χ γ (k * C)) = 0 := by
        intro k
        by_cases hk : k ∈ J
        · have hkC : k * C ∉ J := fun hmem => hC (by simpa using J.mul_mem (J.inv_mem hk) hmem)
          simp only [returnMatrixEntry, hk, hkC, ↓reduceDIte, Matrix.mul_zero, Matrix.trace_zero]
        · simp only [returnMatrixEntry, hk, ↓reduceDIte, Matrix.conjTranspose_zero,
            Matrix.zero_mul, Matrix.trace_zero]
      simp [hzero]
  · intro r c E M hM hE a b c' d' hab hcd
    dsimp only
    unfold rectDiff
    have hident :
        (((r / 2 : ℝ) : ℂ) * ((d' - a : ℝ) : ℂ) ^ 2 +
          ((c.re : ℝ) : ℂ) * ((|d' - a| : ℝ) : ℂ) +
          Complex.I * ((c.im : ℝ) : ℂ) * ((d' - a : ℝ) : ℂ) + E (d' - a)) -
        (((r / 2 : ℝ) : ℂ) * ((c' - a : ℝ) : ℂ) ^ 2 +
          ((c.re : ℝ) : ℂ) * ((|c' - a| : ℝ) : ℂ) +
          Complex.I * ((c.im : ℝ) : ℂ) * ((c' - a : ℝ) : ℂ) + E (c' - a)) -
        (((r / 2 : ℝ) : ℂ) * ((d' - b : ℝ) : ℂ) ^ 2 +
          ((c.re : ℝ) : ℂ) * ((|d' - b| : ℝ) : ℂ) +
          Complex.I * ((c.im : ℝ) : ℂ) * ((d' - b : ℝ) : ℂ) + E (d' - b)) +
        (((r / 2 : ℝ) : ℂ) * ((c' - b : ℝ) : ℂ) ^ 2 +
          ((c.re : ℝ) : ℂ) * ((|c' - b| : ℝ) : ℂ) +
          Complex.I * ((c.im : ℝ) : ℂ) * ((c' - b : ℝ) : ℂ) + E (c' - b)) -
        (r : ℂ) * (((b - a) * (d' - c') : ℝ) : ℂ) =
        ((c.re * (|d' - a| - |c' - a| - |d' - b| + |c' - b|) : ℝ) : ℂ) +
        (E (d' - a) - E (c' - a) - E (d' - b) + E (c' - b)) := by
      push_cast
      ring
    rw [hident]
    have htri := norm_add_le
      ((c.re * (|d' - a| - |c' - a| - |d' - b| + |c' - b|) : ℝ) : ℂ)
      (E (d' - a) - E (c' - a) - E (d' - b) + E (c' - b))
    have hreal : ‖((c.re * (|d' - a| - |c' - a| - |d' - b| + |c' - b|) : ℝ) : ℂ)‖ =
        |c.re| * |(|d' - a| - |c' - a| - |d' - b| + |c' - b|)| := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
    have habs : |c.re| * |(|d' - a| - |c' - a| - |d' - b| + |c' - b|)| ≤
        2 * |c.re| * min (b - a) (d' - c') := by
      have h1 := abs_rect_diff_bound a b c' d' hab hcd
      have h2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg c.re)
      linarith
    have hE4 : ‖E (d' - a) - E (c' - a) - E (d' - b) + E (c' - b)‖ ≤ 4 * M := by
      have h1 := norm_add_le (E (d' - a) - E (c' - a) - E (d' - b)) (E (c' - b))
      have h2 := norm_sub_le (E (d' - a) - E (c' - a)) (E (d' - b))
      have h3 := norm_sub_le (E (d' - a)) (E (c' - a))
      linarith [hE (d' - a), hE (c' - a), hE (d' - b), hE (c' - b)]
    linarith
  · intro n p L hp hL
    have hsqrt_gt : 1 < Real.sqrt p := by
      rw [Real.lt_sqrt (by norm_num)]
      linarith
    have hsqrt_pos : 0 < Real.sqrt p := by linarith
    have hq_nonneg : 0 ≤ (Real.sqrt p)⁻¹ := inv_nonneg.mpr (le_of_lt hsqrt_pos)
    have hq_lt : (Real.sqrt p)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hsqrt_gt
    have hrw : (fun j : ℕ => (Real.sqrt p)⁻¹ ^ (j + 1) * Real.log p * (4 * (n : ℝ) * L)) =
        (fun j : ℕ => ((Real.sqrt p)⁻¹ ^ j) * ((Real.sqrt p)⁻¹ * (Real.log p * (4 * (n : ℝ) * L)))) := by
      ext j
      rw [pow_succ]
      ring
    rw [hrw, tsum_mul_right, tsum_geometric_of_lt_one hq_nonneg hq_lt]
    have hsub_ne : Real.sqrt p - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hsqrt_gt)
    have hsqrt_ne : Real.sqrt p ≠ 0 := ne_of_gt hsqrt_pos
    field_simp [hsub_ne, hsqrt_ne]

/-! ### Section 2.4: Upper rank comparison positive-integer `λ → ∞` limit -/

private lemma tendsto_upperGainFactor :
    Tendsto upperGainFactor atTop (nhds (1 : ℝ)) := by
  have hd : HasDerivAt Real.exp (1 : ℝ) 0 := by simpa using Real.hasDerivAt_exp 0
  have hslope : Tendsto (fun t : ℝ => (Real.exp t - Real.exp 0) / t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 : ℝ)) := by
    have h := hd.tendsto_slope_zero_right
    simpa [smul_eq_mul, div_eq_inv_mul] using h
  have hseq : Tendsto (fun lam : ℕ => (2 : ℝ) / (lam : ℝ)) atTop (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · simpa using tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
    · filter_upwards [eventually_ge_atTop 1] with lam hlam
      exact div_pos (by norm_num) (Nat.cast_pos.mpr hlam)
  have hcomp := hslope.comp hseq
  refine hcomp.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with lam hlam
  have hlam_ne : (lam : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hlam)
  simp only [Function.comp_apply, Real.exp_zero, upperGainFactor]
  field_simp [hlam_ne]

theorem upperGain_of_profile (m : ℕ) (rY : ℤ)
    (D : UpperComparisonProfileData m rY) :
    SatisfiesUpperGainBound m rY := by
  intro lam hlam
  -- Apply the signed rectangle difference bound from prop_2_3_proof to each of the 4 pairs
  let E : ℝ → ℂ := fun x =>
    D.T x - ((((rY : ℝ) / 2 : ℝ) : ℂ) * (x : ℂ) ^ 2 +
      ((D.cConst.re : ℝ) : ℂ) * ((|x| : ℝ) : ℂ) +
      Complex.I * ((D.cConst.im : ℝ) : ℂ) * (x : ℂ))
  have hT_eq : ∀ x : ℝ, D.T x =
      (((rY : ℝ) / 2 : ℝ) : ℂ) * (x : ℂ) ^ 2 +
      ((D.cConst.re : ℝ) : ℂ) * ((|x| : ℝ) : ℂ) +
      Complex.I * ((D.cConst.im : ℝ) : ℂ) * (x : ℂ) + E x := fun x => by
    simp [E]
  have hrect_bound : ∀ (a b c' d' L : ℝ), 1 ≤ L → b - a = L → d' - c' = L →
      |(rectDiff D.T a b c' d').re / L ^ 2 - (rY : ℝ)| ≤
        (2 * |D.cConst.re| + 4 * D.errBound) / L := by
    intro a b c' d' L hL hba hdc
    have hL_pos : (0 : ℝ) < L := by linarith
    have hab : a ≤ b := by linarith
    have hcd : c' ≤ d' := by linarith
    have hbound := prop_2_3_proof.2.1 (rY : ℝ) D.cConst E D.errBound D.herrBound_nonneg
      D.hT_expand a b c' d' hab hcd
    have hTfun : (fun x : ℝ =>
        (((rY : ℝ) / 2 : ℝ) : ℂ) * (x : ℂ) ^ 2 +
        ((D.cConst.re : ℝ) : ℂ) * ((|x| : ℝ) : ℂ) +
        Complex.I * ((D.cConst.im : ℝ) : ℂ) * (x : ℂ) + E x) = D.T := by
      ext x; exact (hT_eq x).symm
    rw [hTfun, hba, hdc, min_self] at hbound
    have hre_le : |(rectDiff D.T a b c' d').re - (rY : ℝ) * L ^ 2| ≤
        2 * |D.cConst.re| * L + 4 * D.errBound := by
      have hre_eq : (rectDiff D.T a b c' d' - ((rY : ℝ) : ℂ) * ((L * L : ℝ) : ℂ)).re =
          (rectDiff D.T a b c' d').re - (rY : ℝ) * L ^ 2 := by
        simp [sq]
      rw [← hre_eq]
      exact le_trans (Complex.abs_re_le_norm _) hbound
    have hdiv : |(rectDiff D.T a b c' d').re / L ^ 2 - (rY : ℝ)| =
        |(rectDiff D.T a b c' d').re - (rY : ℝ) * L ^ 2| / L ^ 2 := by
      have hL2_pos : (0 : ℝ) < L ^ 2 := sq_pos_of_pos hL_pos
      have hsub : (rectDiff D.T a b c' d').re / L ^ 2 - (rY : ℝ) =
          ((rectDiff D.T a b c' d').re - (rY : ℝ) * L ^ 2) / L ^ 2 := by
        field_simp [ne_of_gt hL2_pos]
      rw [hsub, abs_div, abs_of_pos hL2_pos]
    rw [hdiv]
    have hL2_pos : (0 : ℝ) < L ^ 2 := sq_pos_of_pos hL_pos
    have h1 : |(rectDiff D.T a b c' d').re - (rY : ℝ) * L ^ 2| / L ^ 2 ≤
        (2 * |D.cConst.re| * L + 4 * D.errBound) / L ^ 2 :=
      div_le_div_of_nonneg_right hre_le (le_of_lt hL2_pos)
    have h2 : (2 * |D.cConst.re| * L + 4 * D.errBound) / L ^ 2 ≤
        (2 * |D.cConst.re| + 4 * D.errBound) / L := by
      rw [div_le_div_iff₀ hL2_pos hL_pos]
      have h4 : 4 * D.errBound ≤ 4 * D.errBound * L := by
        nlinarith [D.herrBound_nonneg]
      nlinarith
    exact le_trans h1 h2
  have hpair_tendsto : ∀ (f₁ f₂ : ℕ → ℝ),
      Tendsto (fun k => (rectDiff D.T (f₁ k) (f₁ k + D.L0 lam k) (f₂ k) (f₂ k + D.L0 lam k)).re /
        (D.L0 lam k) ^ 2) atTop (nhds (rY : ℝ)) := by
    intro f₁ f₂
    have herr0 : Tendsto (fun k => (2 * |D.cConst.re| + 4 * D.errBound) / D.L0 lam k)
        atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (D.hL0_top lam hlam)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) herr0
    rw [Real.norm_eq_abs]
    exact hrect_bound (f₁ k) (f₁ k + D.L0 lam k) (f₂ k) (f₂ k + D.L0 lam k) (D.L0 lam k)
      (D.hL0_pos lam k hlam) (by ring) (by ring)
  have hQ_tendsto : Tendsto (fun k => fourPairProfileQ D.T (D.L0 lam k) (D.pStar lam k))
      atTop (nhds (rY : ℝ)) := by
    let s : ℕ → ℝ := fun k => -(2 * Real.log (D.pStar lam k))
    have ht00 := hpair_tendsto (fun _ => 0) (fun _ => 0)
    have ht0s := hpair_tendsto (fun _ => 0) s
    have hts0 := hpair_tendsto s (fun _ => 0)
    have htss := hpair_tendsto s s
    have hp0 := D.hpStar_inv_zero lam hlam
    have hsum : Tendsto (fun k =>
        (rectDiff D.T 0 (0 + D.L0 lam k) 0 (0 + D.L0 lam k)).re / (D.L0 lam k) ^ 2 +
        (D.pStar lam k)⁻¹ * ((rectDiff D.T 0 (0 + D.L0 lam k) (s k) (s k + D.L0 lam k)).re / (D.L0 lam k) ^ 2) +
        (D.pStar lam k)⁻¹ * ((rectDiff D.T (s k) (s k + D.L0 lam k) 0 (0 + D.L0 lam k)).re / (D.L0 lam k) ^ 2) +
        (D.pStar lam k)⁻¹ ^ 2 * ((rectDiff D.T (s k) (s k + D.L0 lam k) (s k) (s k + D.L0 lam k)).re / (D.L0 lam k) ^ 2))
        atTop (nhds ((rY : ℝ) + 0 * (rY : ℝ) + 0 * (rY : ℝ) + 0 ^ 2 * (rY : ℝ))) :=
      ((ht00.add (hp0.mul ht0s)).add (hp0.mul hts0)).add ((hp0.pow 2).mul htss)
    have hsum' : Tendsto (fun k =>
        (rectDiff D.T 0 (0 + D.L0 lam k) 0 (0 + D.L0 lam k)).re / (D.L0 lam k) ^ 2 +
        (D.pStar lam k)⁻¹ * ((rectDiff D.T 0 (0 + D.L0 lam k) (s k) (s k + D.L0 lam k)).re / (D.L0 lam k) ^ 2) +
        (D.pStar lam k)⁻¹ * ((rectDiff D.T (s k) (s k + D.L0 lam k) 0 (0 + D.L0 lam k)).re / (D.L0 lam k) ^ 2) +
        (D.pStar lam k)⁻¹ ^ 2 * ((rectDiff D.T (s k) (s k + D.L0 lam k) (s k) (s k + D.L0 lam k)).re / (D.L0 lam k) ^ 2))
        atTop (nhds (rY : ℝ)) := by
      simpa using hsum
    refine hsum'.congr fun k => ?_
    unfold fourPairProfileQ
    dsimp only [s]
    have h1 : (0 : ℝ) + D.L0 lam k = D.L0 lam k := zero_add _
    have h2 : -(2 * Real.log (D.pStar lam k)) + D.L0 lam k =
        D.L0 lam k - 2 * Real.log (D.pStar lam k) := by ring
    rw [h1, h2]
    ring
  have hlhs : Tendsto (fun k =>
      2 * (m : ℝ) * Real.exp (-(m : ℝ) / (lam : ℝ)) * (1 + (D.pStar lam k)⁻¹) - D.errLeft lam k)
      atTop (nhds (2 * (m : ℝ) * Real.exp (-(m : ℝ) / (lam : ℝ)))) := by
    have h1 : Tendsto (fun k => (1 : ℝ) + (D.pStar lam k)⁻¹) atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add (D.hpStar_inv_zero lam hlam)
    have h2 : Tendsto (fun k => 2 * (m : ℝ) * Real.exp (-(m : ℝ) / (lam : ℝ)) *
        (1 + (D.pStar lam k)⁻¹)) atTop
        (nhds (2 * (m : ℝ) * Real.exp (-(m : ℝ) / (lam : ℝ)) * (1 + 0))) :=
      h1.const_mul _
    simpa using h2.sub (D.herrLeft_zero lam hlam)
  have hrhs : Tendsto (fun k =>
      (m : ℝ) * upperGainFactor lam + fourPairProfileQ D.T (D.L0 lam k) (D.pStar lam k) +
        D.errRight lam k)
      atTop (nhds ((m : ℝ) * upperGainFactor lam + (rY : ℝ))) := by
    have h1 : Tendsto (fun k => (m : ℝ) * upperGainFactor lam +
        fourPairProfileQ D.T (D.L0 lam k) (D.pStar lam k)) atTop
        (nhds ((m : ℝ) * upperGainFactor lam + (rY : ℝ))) :=
      tendsto_const_nhds.add hQ_tendsto
    simpa using h1.add (D.herrRight_zero lam hlam)
  refine le_of_tendsto_of_tendsto hlhs hrhs ?_
  exact Filter.Eventually.of_forall fun k => D.hgain_profile lam k hlam

theorem upperGain_limit_le (m : ℕ) (rY : ℤ) (h : SatisfiesUpperGainBound m rY) :
    (m : ℤ) ≤ rY := by
  have h1 : Tendsto (fun lam : ℕ => (-(m : ℝ)) / (lam : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  have h2 : Tendsto (fun lam : ℕ => 2 * (m : ℝ) * Real.exp (-(m : ℝ) / (lam : ℝ)))
      atTop (nhds (2 * (m : ℝ))) := by
    have hexp := (Real.continuous_exp.tendsto 0).comp h1
    simpa [Real.exp_zero] using hexp.const_mul (2 * (m : ℝ))
  have h3 : Tendsto (fun lam : ℕ => (m : ℝ) * upperGainFactor lam + (rY : ℝ))
      atTop (nhds ((m : ℝ) + (rY : ℝ))) := by
    simpa using (tendsto_upperGainFactor.const_mul (m : ℝ)).add tendsto_const_nhds
  have hle_real : 2 * (m : ℝ) ≤ (m : ℝ) + (rY : ℝ) := by
    refine le_of_tendsto_of_tendsto h2 h3 ?_
    filter_upwards [eventually_ge_atTop 1] with lam hlam
    exact h lam hlam
  have hm_le : ((m : ℤ) : ℝ) ≤ (rY : ℝ) := by
    push_cast
    linarith
  exact_mod_cast hm_le

/-- **Outer finite embedding average (Equation `eq:angularreturn`, Section 2.3):**
(1) Compact-group / Haar-compatible scalar-label form (NO `Fintype K` needed): given ANY per-label
inner average `innerVal e` on the `n = ∑_w fDeg w` embedding labels `e : Σ w, Fin (fDeg w)`
matching `n⁻¹ * 2 cos((j / f_w) θ_w) * χ(σ_w)^{j / f_w}` when `f_w ∣ j` and `0` otherwise,
uniformly averaging over all `n` starts recovers `n⁻² * twistedCycleCoeff χ fDeg theta sigma j`;
(2) Finite-group specialization combining (1) with `prop_2_3_proof.1` (`returnTraceAvg`) when
`∑_w fDeg w = J.index`. -/
theorem outer_embedding_return_avg_proof :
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
        (((J.index : ℂ) ^ 2)⁻¹) * twistedCycleCoeff χ fDeg theta sigma j) := by
  have hscalar : ∀ {H WPlace : Type} [Group H] [Fintype WPlace]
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
        (((n : ℂ) ^ 2)⁻¹) * twistedCycleCoeff χ fDeg theta sigma j := by
    intro H WPlace _ _ χ fDeg theta sigma j innerVal n hval
    simp_rw [hval]
    rw [Fintype.sum_sigma]
    unfold twistedCycleCoeff
    have hgroup : ∀ w : WPlace,
        (∑ _s : Fin (fDeg w),
          if fDeg w ∣ j then
            ((n : ℂ))⁻¹ *
              ((2 * Real.cos (((j / fDeg w : ℕ) : ℝ) * theta w) : ℝ) : ℂ) *
              ((χ (sigma w) : ℂ) ^ (j / fDeg w))
          else 0) =
        ((n : ℂ))⁻¹ *
          (if fDeg w ∣ j then
            ((2 * (fDeg w : ℝ) * Real.cos (((j / fDeg w : ℕ) : ℝ) * theta w) : ℝ) : ℂ) *
              ((χ (sigma w) : ℂ) ^ (j / fDeg w))
          else 0) := by
      intro w
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      by_cases hdiv : fDeg w ∣ j
      · simp only [hdiv, ↓reduceIte, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_natCast]
        ring
      · simp only [hdiv, ↓reduceIte, mul_zero]
    simp_rw [hgroup]
    rw [← Finset.mul_sum, ← mul_assoc, ← mul_inv, ← sq]
  refine ⟨hscalar, ?_⟩
  intro K H WPlace _ _ _ _ J _ π χ γ hunit_chi hunit_gam fDeg theta sigma j hdeg_sum C hret hpi htrace
  rw [← hdeg_sum]
  refine hscalar χ fDeg theta sigma j (fun e => returnTraceAvg J π χ γ (C e)) ?_
  intro e
  rw [prop_2_3_proof.1 J π χ γ hunit_chi hunit_gam (C e), ← hdeg_sum]
  by_cases hdiv : fDeg e.1 ∣ j
  · have hmem : C e ∈ J := (hret e).mpr hdiv
    simp only [hmem, hdiv, ↓reduceDIte, ↓reduceIte]
    rw [hpi e hmem, htrace e hmem, map_pow, Units.val_pow_eq_pow_val]
    ring
  · have hmem : C e ∉ J := fun h => hdiv ((hret e).mp h)
    simp only [hmem, hdiv, ↓reduceDIte, ↓reduceIte]

end BSDRankCM
