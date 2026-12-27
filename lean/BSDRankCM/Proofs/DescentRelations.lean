-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BSDRankCM.Defs.DescentRelations
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace BSDRankCM

open scoped BigOperators RealInnerProductSpace TensorProduct
open Filter Topology

/-! ### Section 4.1: Row phase masks, quartet pairing, and downward crossing shift -/

private lemma inner_skew_self {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (A : W →ₗ[ℝ] W) (hskew : ∀ x y : W, ⟪A x, y⟫ = -⟪x, A y⟫) (x : W) :
    ⟪A x, x⟫ = 0 := by
  have h1 := hskew x x
  have h2 : ⟪x, A x⟫ = ⟪A x, x⟫ := real_inner_comm (A x) x
  linarith

private lemma leftOps_inner_apply {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (leftOps : QuatActionOps W false) (ζ : W) (hζ : ‖ζ‖ = 1)
    (g h : Quaternion ℝ) :
    ⟪leftOps.apply g ζ, leftOps.apply h ζ⟫ = quatInner g h := by
  have h11 : ⟪ζ, ζ⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hζ, one_pow]
  have hI0 : ⟪leftOps.Iop ζ, ζ⟫ = 0 := inner_skew_self leftOps.Iop leftOps.I_skew ζ
  have hJ0 : ⟪leftOps.Jop ζ, ζ⟫ = 0 := inner_skew_self leftOps.Jop leftOps.J_skew ζ
  have hK0 : ⟪leftOps.Kop ζ, ζ⟫ = 0 := inner_skew_self leftOps.Kop leftOps.K_skew ζ
  have h0I : ⟪ζ, leftOps.Iop ζ⟫ = 0 := by rw [real_inner_comm, hI0]
  have h0J : ⟪ζ, leftOps.Jop ζ⟫ = 0 := by rw [real_inner_comm, hJ0]
  have h0K : ⟪ζ, leftOps.Kop ζ⟫ = 0 := by rw [real_inner_comm, hK0]
  have hII : ⟪leftOps.Iop ζ, leftOps.Iop ζ⟫ = 1 := by
    rw [leftOps.I_skew]
    have hsq : leftOps.Iop (leftOps.Iop ζ) = -ζ := by
      have := LinearMap.congr_fun leftOps.I_sq ζ
      simpa using this
    rw [hsq, inner_neg_right, neg_neg, h11]
  have hJJ : ⟪leftOps.Jop ζ, leftOps.Jop ζ⟫ = 1 := by
    rw [leftOps.J_skew]
    have hsq : leftOps.Jop (leftOps.Jop ζ) = -ζ := by
      have := LinearMap.congr_fun leftOps.J_sq ζ
      simpa using this
    rw [hsq, inner_neg_right, neg_neg, h11]
  have hKK : ⟪leftOps.Kop ζ, leftOps.Kop ζ⟫ = 1 := by
    rw [leftOps.K_skew]
    have hsq : leftOps.Kop (leftOps.Kop ζ) = -ζ := by
      have := LinearMap.congr_fun leftOps.K_sq ζ
      simpa using this
    rw [hsq, inner_neg_right, neg_neg, h11]
  have hIJ : ⟪leftOps.Iop ζ, leftOps.Jop ζ⟫ = 0 := by
    rw [leftOps.I_skew]
    have hcomp : leftOps.Iop (leftOps.Jop ζ) = leftOps.Kop ζ := by
      have := LinearMap.congr_fun leftOps.IJ_eq ζ
      simpa using this
    rw [hcomp, h0K, neg_zero]
  have hJI : ⟪leftOps.Jop ζ, leftOps.Iop ζ⟫ = 0 := by rw [real_inner_comm, hIJ]
  have hJK : ⟪leftOps.Jop ζ, leftOps.Kop ζ⟫ = 0 := by
    rw [leftOps.J_skew]
    have hcomp : leftOps.Jop (leftOps.Kop ζ) = leftOps.Iop ζ := by
      have := LinearMap.congr_fun leftOps.JK_eq ζ
      simpa using this
    rw [hcomp, h0I, neg_zero]
  have hKJ : ⟪leftOps.Kop ζ, leftOps.Jop ζ⟫ = 0 := by rw [real_inner_comm, hJK]
  have hKI : ⟪leftOps.Kop ζ, leftOps.Iop ζ⟫ = 0 := by
    rw [leftOps.K_skew]
    have hcomp : leftOps.Kop (leftOps.Iop ζ) = leftOps.Jop ζ := by
      have := LinearMap.congr_fun leftOps.KI_eq ζ
      simpa using this
    rw [hcomp, h0J, neg_zero]
  have hIK : ⟪leftOps.Iop ζ, leftOps.Kop ζ⟫ = 0 := by rw [real_inner_comm, hKI]
  simp only [QuatActionOps.apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    conj_trivial, h11, hI0, hJ0, hK0, h0I, h0J, h0K, hII, hJJ, hKK,
    hIJ, hJI, hJK, hKJ, hKI, hIK, quatInner, QuaternionAlgebra.re_mul,
    QuaternionAlgebra.re_star, QuaternionAlgebra.imI_star,
    QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star]
  ring

theorem lemma_4_1_proof :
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
      (σ_w * a)⁻¹ * σ_w = a⁻¹) := by
  refine ⟨?_, ?_, ?_⟩
  · intro H W _ _ _ _ χ leftOps rightOps actH rChi dir i j a b
    unfold horizontalMark
    simpa [inv_inv] using dir.gram_law i j a⁻¹ b⁻¹
  · intro W _ _ leftOps ζ hζ x g j
    rw [leftOps_inner_apply leftOps ζ hζ g (stdQuatUnit j)]
  · intro H _ σ_w a
    group

/-! ### Section 4.2: Quantitative inequalities of Proposition 4.2 -/

theorem prop_4_2_proof :
    (((0.000995 : ℝ) - (10 : ℝ)⁻¹ ^ 88) / (0.001001 : ℝ) > (0.98 : ℝ)) ∧
    (∀ ε : ℝ, 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧
        ∀ ℓ₂ r₁ r₂ : ℝ, 0 ≤ ℓ₂ → ℓ₂ ≤ δ → 0 ≤ r₁ → r₁ ≤ δ → 0 ≤ r₂ → r₂ ≤ δ →
          (1 + ε) * Real.exp (-ℓ₂) * (1 - r₁) * (1 - r₂) > 1 + ε / 2) ∧
    (∀ s₀ P₀ : ℕ, ∃ Pstar : ℕ, P₀ ≤ Pstar ∧
      ((Nat.ceil (Real.exp ((Pstar : ℝ) ^ (80 : ℕ))) : ℝ) ^ s₀) <
        (2 : ℝ) ^ (Pstar ^ (100 : ℕ))) := by
  refine ⟨?_, ?_, ?_⟩
  · have hpow : (10 : ℝ)⁻¹ ^ (88 : ℕ) ≤ (10 : ℝ)⁻¹ ^ (6 : ℕ) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by norm_num)
    have hnum : (0.000994 : ℝ) ≤ (0.000995 : ℝ) - (10 : ℝ)⁻¹ ^ (88 : ℕ) := by
      have h6 : (10 : ℝ)⁻¹ ^ (6 : ℕ) = (0.000001 : ℝ) := by norm_num
      linarith
    rw [gt_iff_lt, lt_div_iff₀ (by norm_num : (0 : ℝ) < 0.001001)]
    linarith
  · intro ε hε
    let f : ℝ → ℝ := fun t => (1 + ε) * Real.exp (-t) * (1 - t) * (1 - t)
    have hf_cont : ContinuousAt f 0 := by
      unfold f
      fun_prop
    have hf0 : 1 + ε / 2 < f 0 := by
      simp only [f, neg_zero, Real.exp_zero, sub_zero, mul_one]
      linarith
    have hev : ∀ᶠ t in nhds (0 : ℝ), 1 + ε / 2 < f t :=
      hf_cont.eventually (Ioi_mem_nhds hf0)
    rw [Metric.eventually_nhds_iff] at hev
    rcases hev with ⟨r, hr_pos, hr⟩
    refine ⟨min (r / 2) (1 / 2), lt_min (half_pos hr_pos) (by norm_num), ?_⟩
    intro ℓ₂ r₁ r₂ hℓ0 hℓδ hr10 hr1δ hr20 hr2δ
    set δ := min (r / 2) (1 / 2) with hδ_def
    have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) (by norm_num)
    have hδ_lt_r : dist δ 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
      have h1 : δ ≤ r / 2 := min_le_left _ _
      linarith
    have hfδ : 1 + ε / 2 < f δ := hr hδ_lt_r
    have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
    have h1δ_nonneg : 0 ≤ 1 - δ := by linarith
    have hexp_le : Real.exp (-δ) ≤ Real.exp (-ℓ₂) := Real.exp_le_exp.mpr (by linarith)
    have h1r1 : 1 - δ ≤ 1 - r₁ := by linarith
    have h1r2 : 1 - δ ≤ 1 - r₂ := by linarith
    have hstep1 : (1 + ε) * Real.exp (-δ) ≤ (1 + ε) * Real.exp (-ℓ₂) :=
      mul_le_mul_of_nonneg_left hexp_le (by linarith)
    have hstep2 : (1 + ε) * Real.exp (-δ) * (1 - δ) ≤ (1 + ε) * Real.exp (-ℓ₂) * (1 - r₁) :=
      mul_le_mul hstep1 h1r1 h1δ_nonneg (mul_nonneg (by linarith) (le_of_lt (Real.exp_pos _)))
    have hstep3 : f δ ≤ (1 + ε) * Real.exp (-ℓ₂) * (1 - r₁) * (1 - r₂) :=
      mul_le_mul hstep2 h1r2 h1δ_nonneg
        (mul_nonneg (mul_nonneg (by linarith) (le_of_lt (Real.exp_pos _))) (by linarith))
    exact lt_of_lt_of_le hfδ hstep3
  · intro s₀ P₀
    let Pstar : ℕ := max P₀ (max 2 (4 * s₀ + 2))
    have hP0 : P₀ ≤ Pstar := le_max_left _ _
    have hP2 : 2 ≤ Pstar := le_trans (le_max_left _ _) (le_max_right _ _)
    have hP1 : 1 ≤ Pstar := by omega
    refine ⟨Pstar, hP0, ?_⟩
    have hceil_lt : (Nat.ceil (Real.exp ((Pstar : ℝ) ^ (80 : ℕ))) : ℝ) <
        Real.exp (((Pstar ^ (80 : ℕ) + 1 : ℕ) : ℝ)) := by
      have h1 : (Nat.ceil (Real.exp ((Pstar : ℝ) ^ (80 : ℕ))) : ℝ) <
          Real.exp ((Pstar : ℝ) ^ (80 : ℕ)) + 1 :=
        Nat.ceil_lt_add_one (le_of_lt (Real.exp_pos _))
      have h2 : (1 : ℝ) ≤ Real.exp ((Pstar : ℝ) ^ (80 : ℕ)) :=
        Real.one_le_exp (by positivity)
      have h3 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h4 : Real.exp ((Pstar : ℝ) ^ (80 : ℕ)) + 1 ≤
          Real.exp 1 * Real.exp ((Pstar : ℝ) ^ (80 : ℕ)) := by nlinarith
      have h5 : Real.exp 1 * Real.exp ((Pstar : ℝ) ^ (80 : ℕ)) =
          Real.exp (((Pstar ^ (80 : ℕ) + 1 : ℕ) : ℝ)) := by
        rw [← Real.exp_add]
        push_cast
        ring_nf
      linarith
    have hpow_le : ((Nat.ceil (Real.exp ((Pstar : ℝ) ^ (80 : ℕ))) : ℝ) ^ s₀) ≤
        (Real.exp (((Pstar ^ (80 : ℕ) + 1 : ℕ) : ℝ))) ^ s₀ :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (le_of_lt hceil_lt) s₀
    have hexp_eq : (Real.exp (((Pstar ^ (80 : ℕ) + 1 : ℕ) : ℝ))) ^ s₀ =
        (Real.exp 1) ^ (s₀ * (Pstar ^ (80 : ℕ) + 1)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    have hexp1_lt4 : Real.exp 1 < (4 : ℝ) := by linarith [Real.exp_one_lt_d9]
    have h4_le : (Real.exp 1) ^ (s₀ * (Pstar ^ (80 : ℕ) + 1)) ≤
        (2 : ℝ) ^ (2 * (s₀ * (Pstar ^ (80 : ℕ) + 1))) := by
      have h1 : (Real.exp 1) ^ (s₀ * (Pstar ^ (80 : ℕ) + 1)) ≤
          (4 : ℝ) ^ (s₀ * (Pstar ^ (80 : ℕ) + 1)) :=
        pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) (le_of_lt hexp1_lt4) _
      have h2 : (4 : ℝ) ^ (s₀ * (Pstar ^ (80 : ℕ) + 1)) =
          (2 : ℝ) ^ (2 * (s₀ * (Pstar ^ (80 : ℕ) + 1))) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← pow_mul]
      linarith
    have hexp_nat_lt : 2 * (s₀ * (Pstar ^ (80 : ℕ) + 1)) < Pstar ^ (100 : ℕ) := by
      have hP_ge : 4 * s₀ + 2 ≤ Pstar := le_trans (le_max_right _ _) (le_max_right _ _)
      have h1 : Pstar ^ (80 : ℕ) + 1 ≤ 2 * Pstar ^ (80 : ℕ) := by
        have hpos : 1 ≤ Pstar ^ (80 : ℕ) := one_le_pow₀ hP1
        omega
      have h2 : 2 * (s₀ * (Pstar ^ (80 : ℕ) + 1)) ≤ 4 * s₀ * Pstar ^ (80 : ℕ) := by
        calc 2 * (s₀ * (Pstar ^ (80 : ℕ) + 1))
            ≤ 2 * (s₀ * (2 * Pstar ^ (80 : ℕ))) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left s₀ h1)
          _ = 4 * s₀ * Pstar ^ (80 : ℕ) := by ring
      have h3 : 4 * s₀ * Pstar ^ (80 : ℕ) < Pstar * Pstar ^ (80 : ℕ) := by
        have hpos : 0 < Pstar ^ (80 : ℕ) := pow_pos (by omega) 80
        exact Nat.mul_lt_mul_of_pos_right (by omega) hpos
      have h4 : Pstar * Pstar ^ (80 : ℕ) ≤ Pstar ^ (100 : ℕ) := by
        have h81 : Pstar * Pstar ^ (80 : ℕ) = Pstar ^ (81 : ℕ) := by
          rw [← pow_succ']
        rw [h81]
        exact Nat.pow_le_pow_right hP1 (by norm_num)
      omega
    have h2_lt : (2 : ℝ) ^ (2 * (s₀ * (Pstar ^ (80 : ℕ) + 1))) < (2 : ℝ) ^ (Pstar ^ (100 : ℕ)) :=
      pow_lt_pow_right₀ (by norm_num) hexp_nat_lt
    linarith

/-! ### Section 4.3: Descent via absolute degree-one place counting -/

theorem prop_4_3_descent_proof :
    (∀ (N q k : ℕ) (ρ : ℝ), 1 ≤ N → 1 ≤ q → 10000 ≤ k → 0 < ρ → ρ < (10 : ℝ)⁻¹ ^ 4 →
      (0.03 : ℝ) * (N : ℝ) * (k : ℝ) +
        (Nat.floor ((10 : ℝ)⁻¹ ^ 5 * (N : ℝ)) : ℝ) * (k : ℝ) +
        (Nat.floor ((10 : ℝ)⁻¹ ^ 5 * (q : ℝ) * (N : ℝ)) : ℝ) * (k : ℝ) / (q : ℝ) +
        (Nat.ceil (ρ * (k : ℝ)) : ℝ) <
      (0.05 : ℝ) * (N : ℝ) * (k : ℝ)) ∧
    (∀ d : DegreeOneCountingData,
      (∀ w : d.Place, (0.98 : ℝ) * (d.h : ℝ) * (d.e : ℝ) ≤ (d.degOneOverW w : ℝ)) ∧
      (∃ C : ℝ, ∀ᶠ x : ℝ in Filter.atTop, (0.98 : ℝ) * (d.e : ℝ) * d.pi1P x ≤ d.pi1Pa x + C) ∧
      d.e = 1) := by
  refine ⟨?_, ?_⟩
  · intro N q k ρ hN hq hk hρ_pos hρ_lt
    have hN' : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hq' : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hq)
    have hk' : (10000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
    have hf1 : (Nat.floor ((10 : ℝ)⁻¹ ^ 5 * (N : ℝ)) : ℝ) ≤ (10 : ℝ)⁻¹ ^ 5 * (N : ℝ) :=
      Nat.floor_le (by positivity)
    have hf2 : (Nat.floor ((10 : ℝ)⁻¹ ^ 5 * (q : ℝ) * (N : ℝ)) : ℝ) ≤
        (10 : ℝ)⁻¹ ^ 5 * (q : ℝ) * (N : ℝ) :=
      Nat.floor_le (by positivity)
    have hf2_div : (Nat.floor ((10 : ℝ)⁻¹ ^ 5 * (q : ℝ) * (N : ℝ)) : ℝ) * (k : ℝ) / (q : ℝ) ≤
        (10 : ℝ)⁻¹ ^ 5 * (N : ℝ) * (k : ℝ) := by
      rw [div_le_iff₀ hq']
      have := mul_le_mul_of_nonneg_right hf2 (le_of_lt hk_pos)
      linarith
    have hceil : (Nat.ceil (ρ * (k : ℝ)) : ℝ) < ρ * (k : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hρk : ρ * (k : ℝ) < (10 : ℝ)⁻¹ ^ 4 * (k : ℝ) :=
      mul_lt_mul_of_pos_right hρ_lt hk_pos
    have h1_le : (1 : ℝ) ≤ (10 : ℝ)⁻¹ ^ 4 * (k : ℝ) := by
      have : (10 : ℝ)⁻¹ ^ 4 * (10000 : ℝ) = 1 := by norm_num
      nlinarith
    have hk_le_Nk : (k : ℝ) ≤ (N : ℝ) * (k : ℝ) := by nlinarith
    have hterm1 : (Nat.floor ((10 : ℝ)⁻¹ ^ 5 * (N : ℝ)) : ℝ) * (k : ℝ) ≤
        (10 : ℝ)⁻¹ ^ 5 * (N : ℝ) * (k : ℝ) := by
      have := mul_le_mul_of_nonneg_right hf1 (le_of_lt hk_pos)
      linarith
    have hNk_pos : (0 : ℝ) < (N : ℝ) * (k : ℝ) := mul_pos (by linarith) hk_pos
    have hpow5 : (10 : ℝ)⁻¹ ^ 5 = (0.00001 : ℝ) := by norm_num
    have hpow4 : (10 : ℝ)⁻¹ ^ 4 = (0.0001 : ℝ) := by norm_num
    nlinarith
  · intro d
    have hh_pos : (0 : ℝ) < (d.h : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one d.hh_pos)
    have he_pos : (0 : ℝ) < (d.e : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one d.he_pos)
    have hlocal : ∀ w : d.Place, (0.98 : ℝ) * (d.h : ℝ) * (d.e : ℝ) ≤ (d.degOneOverW w : ℝ) := by
      intro w
      have htot := d.hmass_total w
      have hsplit : ∑ v' ∈ d.fiber w, d.mass v' =
          ∑ v' ∈ (d.fiber w).filter (fun v' => d.resDeg v' = 1), d.mass v' := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun v' hv' hnot => ?_
        have hne1 : d.resDeg v' ≠ 1 := by
          intro h1
          exact hnot (Finset.mem_filter.mpr ⟨hv', h1⟩)
        have hgt1 : 1 < d.resDeg v' := Nat.lt_of_le_of_ne (d.hresDeg_pos v') hne1.symm
        exact d.hmass_higher_zero v' hgt1
      have hsum_ub : ∑ v' ∈ (d.fiber w).filter (fun v' => d.resDeg v' = 1), d.mass v' ≤
          ((d.degOneOverW w : ℝ)) / ((d.h : ℝ) * (d.e : ℝ)) := by
        have hle_each : ∀ v' ∈ (d.fiber w).filter (fun v' => d.resDeg v' = 1),
            d.mass v' ≤ (1 : ℝ) / ((d.h : ℝ) * (d.e : ℝ)) := by
          intro v' hv'
          have h1 : d.resDeg v' = 1 := (Finset.mem_filter.mp hv').2
          have hub := d.hmass_ub v'
          simpa [h1] using hub
        have hsum_le := Finset.sum_le_sum hle_each
        rw [Finset.sum_const, nsmul_eq_mul] at hsum_le
        unfold DegreeOneCountingData.degOneOverW
        calc ∑ v' ∈ (d.fiber w).filter (fun v' => d.resDeg v' = 1), d.mass v'
            ≤ (((d.fiber w).filter (fun v' => d.resDeg v' = 1)).card : ℝ) *
                ((1 : ℝ) / ((d.h : ℝ) * (d.e : ℝ))) := hsum_le
          _ = (((d.fiber w).filter (fun v' => d.resDeg v' = 1)).card : ℝ) /
                ((d.h : ℝ) * (d.e : ℝ)) := by ring
      have hratio : (0.98 : ℝ) ≤ (d.degOneOverW w : ℝ) / ((d.h : ℝ) * (d.e : ℝ)) := by
        linarith [htot, hsplit, hsum_ub]
      have h1 := (le_div_iff₀ (mul_pos hh_pos he_pos)).mp hratio
      linarith
    have hglobal : ∃ C : ℝ, ∀ᶠ x : ℝ in Filter.atTop,
        (0.98 : ℝ) * (d.e : ℝ) * d.pi1P x ≤ d.pi1Pa x + C := by
      rcases d.hP_count_ub with ⟨C₁, hP_ub⟩
      refine ⟨(0.98 : ℝ) * (d.e : ℝ) * C₁, ?_⟩
      filter_upwards [hP_ub, d.hPa_count_lb] with x hxP hxPa
      have hsum_lb : ((d.splitPlaces x).card : ℝ) * ((0.98 : ℝ) * (d.h : ℝ) * (d.e : ℝ)) ≤
          ∑ w ∈ d.splitPlaces x, (d.degOneOverW w : ℝ) := by
        have hconst : ((d.splitPlaces x).card : ℝ) * ((0.98 : ℝ) * (d.h : ℝ) * (d.e : ℝ)) =
            ∑ _w ∈ d.splitPlaces x, ((0.98 : ℝ) * (d.h : ℝ) * (d.e : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        rw [hconst]
        exact Finset.sum_le_sum fun w _ => hlocal w
      unfold DegreeOneCountingData.degOneOverW at hsum_lb
      have hmulP : (0.98 : ℝ) * (d.e : ℝ) * d.pi1P x ≤
          (0.98 : ℝ) * (d.e : ℝ) * ((d.h : ℝ) * ((d.splitPlaces x).card : ℝ) + C₁) :=
        mul_le_mul_of_nonneg_left hxP (by positivity)
      linarith
    refine ⟨hlocal, hglobal, ?_⟩
    rcases hglobal with ⟨C, hC⟩
    have hLi_pos : ∀ᶠ x in atTop, (0 : ℝ) < d.Li x :=
      d.hLi_top.eventually (eventually_gt_atTop (0 : ℝ))
    have hC_div : Tendsto (fun x => C / d.Li x) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop d.hLi_top
    have hlhs : Tendsto (fun x => (0.98 : ℝ) * (d.e : ℝ) * (d.pi1P x / d.Li x))
        atTop (nhds ((0.98 : ℝ) * (d.e : ℝ))) := by
      simpa using d.hpi1P_asymp.const_mul ((0.98 : ℝ) * (d.e : ℝ))
    have hrhs : Tendsto (fun x => d.pi1Pa x / d.Li x + C / d.Li x) atTop (nhds 1) := by
      simpa using d.hpi1Pa_asymp.add hC_div
    have hle_real : (0.98 : ℝ) * (d.e : ℝ) ≤ 1 := by
      refine le_of_tendsto_of_tendsto hlhs hrhs ?_
      filter_upwards [hC, hLi_pos] with x hx hLix
      have hdiv := div_le_div_of_nonneg_right hx (le_of_lt hLix)
      have hl : (0.98 : ℝ) * (d.e : ℝ) * d.pi1P x / d.Li x =
          (0.98 : ℝ) * (d.e : ℝ) * (d.pi1P x / d.Li x) := by ring
      have hr : (d.pi1Pa x + C) / d.Li x = d.pi1Pa x / d.Li x + C / d.Li x :=
        add_div _ _ _
      linarith
    have he_lt2 : d.e < 2 := by
      by_contra hge
      have h2 : (2 : ℝ) ≤ (d.e : ℝ) := by exact_mod_cast (not_lt.mp hge)
      linarith
    have := d.he_pos
    omega

/-! ### Section 4.3: Equivariance at prescribed Frobenius `σ_w = a⁻¹` -/

theorem prop_4_3_equivariance_proof {H Point : Type*} [Group H] {r : ℕ}
    {smul : H → Point → Point} (D : FrobeniusEquivarianceData H r Point smul) :
    ∀ (i : Fin r) (a : H), D.X i a = smul a (D.X i 1) := by
  intro i a
  have heq : D.X i 1 = smul a⁻¹ (D.X i a) := by
    by_contra hne
    have h1 := D.hsep_pencil i a hne
    have h2 := D.hgap_prop42 i a
    linarith
  calc D.X i a = smul 1 (D.X i a) := (D.smul_one _).symm
    _ = smul (a * a⁻¹) (D.X i a) := by rw [mul_inv_cancel]
    _ = smul a (smul a⁻¹ (D.X i a)) := D.smul_mul a a⁻¹ (D.X i a)
    _ = smul a (D.X i 1) := by rw [← heq]

/-! ### Section 4.3: Integral relations, real regular Gram operator & injectivity -/

private lemma char_norm_one {H : Type*} [Group H] [Fintype H]
    (χ : H →* ℂˣ) (h : H) : ‖(χ h : ℂ)‖ = 1 := by
  have hpow : (χ h : ℂ) ^ Fintype.card H = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one, map_one, Units.val_one]
  have hnp : ‖(χ h : ℂ)‖ ^ Fintype.card H = 1 := by
    rw [← norm_pow, hpow, norm_one]
  have hpos : 0 < Fintype.card H := Fintype.card_pos_iff.mpr ⟨1⟩
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (Nat.ne_of_gt hpos)).mp hnp

private lemma char_star_eq_inv {H : Type*} [Group H] [Fintype H]
    (χ : H →* ℂˣ) (h : H) : star (χ h : ℂ) = (χ h⁻¹ : ℂ) := by
  have hmul : star (χ h : ℂ) * (χ h : ℂ) = 1 := by
    rw [RCLike.star_def, Complex.conj_mul', char_norm_one χ h, Complex.ofReal_one, one_pow]
  have hinv : (χ h⁻¹ : ℂ) * (χ h : ℂ) = 1 := by
    rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]
  exact mul_right_cancel₀ (Units.ne_zero (χ h)) (hmul.trans hinv.symm)

private lemma sum_nontrivial_char {H : Type*} [Group H] [Fintype H]
    (ψ : H →* ℂˣ) (hne : ψ ≠ 1) : ∑ x : H, (ψ x : ℂ) = 0 := by
  have hex : ∃ g : H, (ψ g : ℂ) ≠ 1 := by
    by_contra hall
    push Not at hall
    apply hne
    ext g
    exact hall g
  rcases hex with ⟨g, hg⟩
  have hshift : (ψ g : ℂ) * ∑ x : H, (ψ x : ℂ) = ∑ x : H, (ψ x : ℂ) := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun x => ?_)
    simp [map_mul, Units.val_mul]
  have h0 : ((ψ g : ℂ) - 1) * ∑ x : H, (ψ x : ℂ) = 0 := by
    rw [sub_mul, one_mul, hshift, sub_self]
  exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hg)

private lemma sum_char_sq_zero {H : Type*} [Group H] [Fintype H]
    (χ : H →* ℂˣ) (h_nonreal : χ * χ ≠ 1) :
    ∑ c : H, (χ c : ℂ) ^ 2 = 0 := by
  have h := sum_nontrivial_char (χ * χ) h_nonreal
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun c _ => ?_
  change (χ c : ℂ) ^ 2 = ((χ c * χ c : ℂˣ) : ℂ)
  rw [Units.val_mul, sq]

private lemma sum_star_char_sq_zero {H : Type*} [Group H] [Fintype H]
    (χ : H →* ℂˣ) (h_nonreal : χ * χ ≠ 1) :
    ∑ c : H, (star (χ c : ℂ)) ^ 2 = 0 := by
  have h := congr_arg star (sum_char_sq_zero χ h_nonreal)
  simpa [map_sum, map_pow] using h

private lemma sum_re_chi_mul_re_chi {H : Type*} [Group H] [Fintype H]
    (χ : H →* ℂˣ) (h_nonreal : χ * χ ≠ 1) (a b : H) :
    ∑ c : H, (χ (c⁻¹ * a) : ℂ).re * (χ (c⁻¹ * b) : ℂ).re =
      ((Fintype.card H : ℝ) / 2) * (χ (a⁻¹ * b) : ℂ).re := by
  have hC : ((∑ c : H, (χ (c⁻¹ * a) : ℂ).re * (χ (c⁻¹ * b) : ℂ).re : ℝ) : ℂ) =
      ((((Fintype.card H : ℝ) / 2) * (χ (a⁻¹ * b) : ℂ).re : ℝ) : ℂ) := by
    have hre : ∀ z : ℂ, (z.re : ℂ) = (z + star z) / 2 := fun z => by
      simpa [RCLike.star_def] using (Complex.re_eq_add_conj z)
    push_cast
    have hterm : ∀ c : H,
        ((χ (c⁻¹ * a) : ℂ).re : ℂ) * ((χ (c⁻¹ * b) : ℂ).re : ℂ) =
        ((star (χ c : ℂ)) ^ 2 * ((χ a : ℂ) * (χ b : ℂ)) +
         (χ c : ℂ) ^ 2 * (star (χ a : ℂ) * star (χ b : ℂ)) +
         ((χ (a⁻¹ * b) : ℂ) + star (χ (a⁻¹ * b) : ℂ))) / 4 := by
      intro c
      rw [hre, hre]
      have hca : (χ (c⁻¹ * a) : ℂ) = star (χ c : ℂ) * (χ a : ℂ) := by
        rw [map_mul, Units.val_mul, ← char_star_eq_inv χ c]
      have hcb : (χ (c⁻¹ * b) : ℂ) = star (χ c : ℂ) * (χ b : ℂ) := by
        rw [map_mul, Units.val_mul, ← char_star_eq_inv χ c]
      have hsca : star (χ (c⁻¹ * a) : ℂ) = (χ c : ℂ) * star (χ a : ℂ) := by
        rw [hca, star_mul', star_star]
      have hscb : star (χ (c⁻¹ * b) : ℂ) = (χ c : ℂ) * star (χ b : ℂ) := by
        rw [hcb, star_mul', star_star]
      have hcc : star (χ c : ℂ) * (χ c : ℂ) = 1 := by
        rw [char_star_eq_inv, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]
      have hab : (χ (a⁻¹ * b) : ℂ) = star (χ a : ℂ) * (χ b : ℂ) := by
        rw [map_mul, Units.val_mul, ← char_star_eq_inv χ a]
      have hsab : star (χ (a⁻¹ * b) : ℂ) = (χ a : ℂ) * star (χ b : ℂ) := by
        rw [hab, star_mul', star_star]
      rw [hsca, hscb, hsab, hca, hcb, hab]
      linear_combination ((χ a : ℂ) * star (χ b : ℂ) + star (χ a : ℂ) * (χ b : ℂ)) / 4 * hcc
    simp_rw [hterm, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_mul,
      sum_star_char_sq_zero χ h_nonreal, sum_char_sq_zero χ h_nonreal, zero_mul, zero_add,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hre (χ (a⁻¹ * b) : ℂ)]
    ring
  exact_mod_cast hC

private lemma realRegProj_gram_id {H : Type*} [Group H] [Fintype H]
    (χ : H →* ℂˣ) (h_nonreal : χ * χ ≠ 1) (v : H → ℝ) :
    ∑ a : H, ∑ b : H, v a * v b * (χ (a⁻¹ * b) : ℂ).re =
      ((Fintype.card H : ℝ) / 2) * ∑ c : H, (realRegProj χ v c) ^ 2 := by
  have hH_ne : (Fintype.card H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold realRegProj
  have hrhs : ((Fintype.card H : ℝ) / 2) *
      ∑ c : H, ((2 / (Fintype.card H : ℝ)) * ∑ a : H, (χ (c⁻¹ * a) : ℂ).re * v a) ^ 2 =
      (2 / (Fintype.card H : ℝ)) *
        ∑ a : H, ∑ b : H, v a * v b *
          (∑ c : H, (χ (c⁻¹ * a) : ℂ).re * (χ (c⁻¹ * b) : ℂ).re) := by
    have hsq : ∀ c : H,
        ((2 / (Fintype.card H : ℝ)) * ∑ a : H, (χ (c⁻¹ * a) : ℂ).re * v a) ^ 2 =
        (2 / (Fintype.card H : ℝ)) ^ 2 *
          ∑ a : H, ∑ b : H, v a * v b * ((χ (c⁻¹ * a) : ℂ).re * (χ (c⁻¹ * b) : ℂ).re) := by
      intro c
      rw [mul_pow]
      congr 1
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      ring
    simp_rw [hsq, ← Finset.mul_sum]
    have hcoeff : ((Fintype.card H : ℝ) / 2) * (2 / (Fintype.card H : ℝ)) ^ 2 =
        2 / (Fintype.card H : ℝ) := by
      field_simp [hH_ne]
    rw [← mul_assoc, hcoeff]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
  rw [hrhs]
  simp_rw [sum_re_chi_mul_re_chi χ h_nonreal]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  field_simp [hH_ne]

private lemma realRegProj_fixes_re_mul_star {H : Type*} [Group H] [Fintype H]
    (χ : H →* ℂˣ) (h_nonreal : χ * χ ≠ 1) (α : ℂ) (a : H) :
    realRegProj χ (fun b => (α * star (χ b : ℂ)).re) a = (α * star (χ a : ℂ)).re := by
  have hH_ne : (Fintype.card H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold realRegProj
  have hC : ((∑ b : H, (χ (a⁻¹ * b) : ℂ).re * (α * star (χ b : ℂ)).re : ℝ) : ℂ) =
      (((Fintype.card H : ℝ) / 2 * (α * star (χ a : ℂ)).re : ℝ) : ℂ) := by
    have hre : ∀ z : ℂ, (z.re : ℂ) = (z + star z) / 2 := fun z => by
      simpa [RCLike.star_def] using (Complex.re_eq_add_conj z)
    push_cast
    have hterm : ∀ b : H,
        ((χ (a⁻¹ * b) : ℂ).re : ℂ) * ((α * star (χ b : ℂ)).re : ℂ) =
        ((χ b : ℂ) ^ 2 * (star (χ a : ℂ) * star α) +
         (star (χ b : ℂ)) ^ 2 * ((χ a : ℂ) * α) +
         (α * star (χ a : ℂ) + star (α * star (χ a : ℂ)))) / 4 := by
      intro b
      rw [hre, hre]
      have hab : (χ (a⁻¹ * b) : ℂ) = star (χ a : ℂ) * (χ b : ℂ) := by
        rw [map_mul, Units.val_mul, ← char_star_eq_inv χ a]
      have hsab : star (χ (a⁻¹ * b) : ℂ) = (χ a : ℂ) * star (χ b : ℂ) := by
        rw [hab, star_mul', star_star]
      have hbb : (χ b : ℂ) * star (χ b : ℂ) = 1 := by
        rw [char_star_eq_inv, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
      rw [hsab, hab, star_mul', star_mul', star_star, star_star]
      linear_combination (star (χ a : ℂ) * α + (χ a : ℂ) * star α) / 4 * hbb
    simp_rw [hterm, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_mul,
      sum_char_sq_zero χ h_nonreal, sum_star_char_sq_zero χ h_nonreal, zero_mul, zero_add,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hre (α * star (χ a : ℂ))]
    ring
  have hR : ∑ b : H, (χ (a⁻¹ * b) : ℂ).re * (α * star (χ b : ℂ)).re =
      (Fintype.card H : ℝ) / 2 * (α * star (χ a : ℂ)).re := by
    exact_mod_cast hC
  rw [hR]
  field_simp [hH_ne]

private lemma sum_sq_re_mul_star {H : Type*} [Group H] [Fintype H]
    (χ : H →* ℂˣ) (h_nonreal : χ * χ ≠ 1) (α : ℂ) :
    ∑ a : H, ((α * star (χ a : ℂ)).re) ^ 2 = ((Fintype.card H : ℝ) / 2) * ‖α‖ ^ 2 := by
  have hC : ((∑ a : H, ((α * star (χ a : ℂ)).re) ^ 2 : ℝ) : ℂ) =
      ((((Fintype.card H : ℝ) / 2) * ‖α‖ ^ 2 : ℝ) : ℂ) := by
    have hre : ∀ z : ℂ, (z.re : ℂ) = (z + star z) / 2 := fun z => by
      simpa [RCLike.star_def] using (Complex.re_eq_add_conj z)
    push_cast
    have hterm : ∀ a : H,
        (((α * star (χ a : ℂ)).re : ℂ)) ^ 2 =
        ((star (χ a : ℂ)) ^ 2 * α ^ 2 + (χ a : ℂ) ^ 2 * (star α) ^ 2 +
         2 * (α * star α)) / 4 := by
      intro a
      rw [hre]
      have haa : (χ a : ℂ) * star (χ a : ℂ) = 1 := by
        rw [char_star_eq_inv, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
      rw [star_mul', star_star]
      linear_combination (2 * α * star α) / 4 * haa
    simp_rw [hterm, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_mul,
      sum_star_char_sq_zero χ h_nonreal, sum_char_sq_zero χ h_nonreal, zero_mul, zero_add,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hnorm : α * star α = ((‖α‖ : ℂ) ^ 2) := by
      rw [RCLike.star_def, Complex.mul_conj']
    rw [hnorm]
    ring
  exact_mod_cast hC

/-- Rational-to-real kernel extension for the point map `T : (Fin rChi × H → ℚ) →ₗ[ℚ] MWQ`:
every real kernel vector `v : Fin rChi → H → ℝ` (satisfying `∑ i, ∑ a, v i a ⊗ₜ X i a = 0` in
`ℝ ⊗[ℚ] MWQ`) is the pointwise limit of rational kernel vectors `vQ n : Fin rChi → H → ℚ`
(satisfying `∑ i, ∑ a, vQ n i a • X i a = 0` in `MWQ`), hence inherits the Gram relation inequality! -/
private lemma charRelation_real_kernel_ext {H MWQ : Type} [Group H] [Fintype H]
    [AddCommGroup MWQ] [Module ℚ MWQ] [FiniteDimensional ℚ MWQ]
    {mwRepQ : Representation ℚ H MWQ} {χ : H →* ℂˣ} {rChi : ℕ} {X : Fin rChi → H → MWQ}
    (D : CharRelationData mwRepQ χ rChi X) (v : Fin rChi → H → ℝ)
    (hv : (∑ i : Fin rChi, ∑ a : H, (v i a : ℝ) ⊗ₜ[ℚ] X i a : ℝ ⊗[ℚ] MWQ) = 0) :
    D.cVal ^ 2 * (∑ i : Fin rChi, ∑ a : H, ∑ b : H,
        v i a * v i b * (χ (a⁻¹ * b) : ℂ).re) ≤
      10 * ((rChi * Fintype.card H : ℕ) : ℝ) * D.betaVal * D.lamVal *
        (∑ i : Fin rChi, ∑ a : H, (v i a) ^ 2) := by
  classical
  -- Step 1: Define the ℚ-linear point map T : (Fin rChi × H → ℚ) →ₗ[ℚ] MWQ
  let T : (Fin rChi × H → ℚ) →ₗ[ℚ] MWQ :=
    { toFun := fun u => ∑ p : Fin rChi × H, u p • X p.1 p.2
      map_add' := fun u₁ u₂ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c u => by simp [mul_smul, Finset.smul_sum] }
  let KQ : Submodule ℚ (Fin rChi × H → ℚ) := LinearMap.ker T
  -- Step 2: Decompose (Fin rChi × H → ℚ) = KQ ⊕ C with a ℚ-linear left inverse L of T|_C
  obtain ⟨C, hcompl⟩ := Submodule.exists_isCompl KQ
  let TC : C →ₗ[ℚ] MWQ := T.comp C.subtype
  have hTC_inj : LinearMap.ker TC = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro c hc
    have hmemK : (c : Fin rChi × H → ℚ) ∈ KQ := hc
    have hmemC : (c : Fin rChi × H → ℚ) ∈ C := c.2
    have hzero : (c : Fin rChi × H → ℚ) = 0 := by
      have : (c : Fin rChi × H → ℚ) ∈ KQ ⊓ C := ⟨hmemK, hmemC⟩
      rwa [hcompl.inf_eq_bot, Submodule.mem_bot] at this
    exact Subtype.ext hzero
  obtain ⟨LC, hLC⟩ := TC.exists_leftInverse_of_injective hTC_inj
  let L : MWQ →ₗ[ℚ] (Fin rChi × H → ℚ) := C.subtype.comp LC
  let PK : (Fin rChi × H → ℚ) →ₗ[ℚ] KQ := Submodule.projectionOnto KQ C hcompl
  -- Step 3: Exact ℚ-linear identity id = KQ.subtype ∘ PK + L ∘ T
  have hid : KQ.subtype.comp PK + L.comp T = LinearMap.id := by
    apply LinearMap.ext
    intro u
    have hu_mem : u ∈ KQ ⊔ C := by rw [hcompl.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hu_mem with ⟨k, hk, c, hc, rfl⟩
    have hPK_k : PK k = ⟨k, hk⟩ := Submodule.projectionOnto_apply_left hcompl ⟨k, hk⟩
    have hPK_c : PK c = 0 := Submodule.projectionOnto_apply_right hcompl ⟨c, hc⟩
    have hTk : T k = 0 := hk
    have hLCc : LC (TC ⟨c, hc⟩) = ⟨c, hc⟩ := LinearMap.congr_fun hLC ⟨c, hc⟩
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, map_add,
      hPK_k, hPK_c, hTk, map_zero, Submodule.coe_subtype,
      add_zero, zero_add, L]
    change k + (LC (TC ⟨c, hc⟩) : Fin rChi × H → ℚ) = k + c
    rw [hLCc]
  -- Step 4: Base-change id = KQ.subtype ∘ PK + L ∘ T to ℝ and apply to v_t = ∑ p, v p ⊗ₜ e_p
  let vt : ℝ ⊗[ℚ] (Fin rChi × H → ℚ) :=
    ∑ p : Fin rChi × H, (v p.1 p.2 : ℝ) ⊗ₜ[ℚ] Pi.single p (1 : ℚ)
  have hT_vt : LinearMap.baseChange ℝ T vt = 0 := by
    simp only [vt, map_sum, LinearMap.baseChange_tmul]
    have hT_single : ∀ p : Fin rChi × H, T (Pi.single p (1 : ℚ)) = X p.1 p.2 := fun p => by
      simp [T, Pi.single_apply]
    simp_rw [hT_single, Fintype.sum_prod_type]
    exact hv
  have hvt_in_K : (LinearMap.baseChange ℝ KQ.subtype) ((LinearMap.baseChange ℝ PK) vt) = vt := by
    have hbase := LinearMap.congr_fun (congr_arg (LinearMap.baseChange ℝ) hid) vt
    simp only [LinearMap.baseChange_add, LinearMap.baseChange_comp, LinearMap.baseChange_id,
      LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, hT_vt, map_zero, add_zero] at hbase
    exact hbase
  -- Step 5: Expand (PK.baseChange ℝ) vt in a ℚ-basis b of KQ to write v as ℝ-linear combo of b_k ∈ KQ
  let b := Module.finBasis ℚ KQ
  let bR := b.baseChange ℝ
  let coeff : Fin (Module.finrank ℚ KQ) → ℝ := fun k => bR.repr ((LinearMap.baseChange ℝ PK) vt) k
  have hPK_eq : (LinearMap.baseChange ℝ PK) vt =
      ∑ k : Fin (Module.finrank ℚ KQ), (coeff k : ℝ) ⊗ₜ[ℚ] (b k) := by
    have hsum := (bR.sum_repr ((LinearMap.baseChange ℝ PK) vt)).symm
    refine hsum.trans ?_
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [bR, coeff, TensorProduct.smul_tmul']
  let evalR : (ℝ ⊗[ℚ] (Fin rChi × H → ℚ)) →ₗ[ℝ] (Fin rChi × H → ℝ) :=
    TensorProduct.AlgebraTensorModule.lift
      { toFun := fun r =>
          { toFun := fun f p => r * (f p : ℝ)
            map_add' := fun f₁ f₂ => by ext p; simp [mul_add]
            map_smul' := fun q f => by ext p; simp [Rat.smul_def]; ring }
        map_add' := fun r₁ r₂ => by ext f p; simp [add_mul]
        map_smul' := fun c r => by ext f p; simp [mul_assoc] }
  have hv_combo : ∀ (i : Fin rChi) (a : H),
      v i a = ∑ k : Fin (Module.finrank ℚ KQ), coeff k * (((b k : KQ) : Fin rChi × H → ℚ) (i, a) : ℝ) := by
    intro i a
    have hlhs : evalR vt (i, a) = v i a := by
      simp only [vt, map_sum, Finset.sum_apply]
      have htmul : ∀ p : Fin rChi × H,
          evalR ((v p.1 p.2 : ℝ) ⊗ₜ[ℚ] Pi.single p (1 : ℚ)) (i, a) =
          if p = (i, a) then v p.1 p.2 else 0 := fun p => by
        change v p.1 p.2 * (((Pi.single p (1 : ℚ) : Fin rChi × H → ℚ) (i, a) : ℚ) : ℝ) = _
        by_cases hp : p = (i, a) <;> simp [hp, eq_comm]
      simp_rw [htmul]
      simp
    have hrhs : evalR ((LinearMap.baseChange ℝ KQ.subtype) ((LinearMap.baseChange ℝ PK) vt)) (i, a) =
        ∑ k : Fin (Module.finrank ℚ KQ), coeff k * (((b k : KQ) : Fin rChi × H → ℚ) (i, a) : ℝ) := by
      rw [hPK_eq, map_sum, map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [LinearMap.baseChange_tmul]
      rfl
    rw [← hlhs, ← hvt_in_K, hrhs]
  -- Step 6: Approximate each coeff k by rationals q n k → coeff k, giving rational kernel vectors vQ n
  have happrox : ∀ (k : Fin (Module.finrank ℚ KQ)) (n : ℕ),
      ∃ q : ℚ, coeff k - 1 / ((n : ℝ) + 1) < (q : ℝ) ∧ (q : ℝ) < coeff k + 1 / ((n : ℝ) + 1) := by
    intro k n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    exact exists_rat_btwn (by linarith)
  choose q hq_lo hq_hi using happrox
  have hq_tendsto : ∀ k : Fin (Module.finrank ℚ KQ),
      Tendsto (fun n : ℕ => (q k n : ℝ)) atTop (nhds (coeff k)) := by
    intro k
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hinv
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hq_lo k n, hq_hi k n]
  let vQ : ℕ → Fin rChi → H → ℚ := fun n i a =>
    ∑ k : Fin (Module.finrank ℚ KQ), q k n * ((b k : KQ) : Fin rChi × H → ℚ) (i, a)
  have hvQ_ker : ∀ n : ℕ, (∑ i : Fin rChi, ∑ a : H, vQ n i a • X i a) = 0 := by
    intro n
    have hsum : (∑ i : Fin rChi, ∑ a : H, vQ n i a • X i a) =
        ∑ k : Fin (Module.finrank ℚ KQ), q k n • T ((b k : KQ) : Fin rChi × H → ℚ) := by
      have h1 : (∑ i : Fin rChi, ∑ a : H, vQ n i a • X i a) =
          ∑ p : Fin rChi × H, ∑ k : Fin (Module.finrank ℚ KQ),
            q k n • (((b k : KQ) : Fin rChi × H → ℚ) p • X p.1 p.2) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
        simp only [vQ, Finset.sum_smul, mul_smul]
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [T, LinearMap.coe_mk, AddHom.coe_mk, Finset.smul_sum]
    rw [hsum]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hk : T ((b k : KQ) : Fin rChi × H → ℚ) = 0 := (b k).2
    rw [hk, smul_zero]
  have hvQ_tendsto : ∀ (i : Fin rChi) (a : H),
      Tendsto (fun n : ℕ => (vQ n i a : ℝ)) atTop (nhds (v i a)) := by
    intro i a
    rw [hv_combo i a]
    have hfun : (fun n : ℕ => (vQ n i a : ℝ)) =
        fun n => ∑ k : Fin (Module.finrank ℚ KQ),
          (q k n : ℝ) * (((b k : KQ) : Fin rChi × H → ℚ) (i, a) : ℝ) := by
      ext n
      simp [vQ]
    rw [hfun]
    exact tendsto_finsetSum _ fun k _ => (hq_tendsto k).mul tendsto_const_nhds
  -- Step 7: Pass D.hrel_bound (vQ n) to the limit n → ∞
  have hlhs_tendsto : Tendsto (fun n : ℕ =>
      D.cVal ^ 2 * (∑ i : Fin rChi, ∑ a : H, ∑ b : H,
        (vQ n i a : ℝ) * (vQ n i b : ℝ) * (χ (a⁻¹ * b) : ℂ).re))
      atTop (nhds (D.cVal ^ 2 * (∑ i : Fin rChi, ∑ a : H, ∑ b : H,
        v i a * v i b * (χ (a⁻¹ * b) : ℂ).re))) :=
    tendsto_const_nhds.mul <| tendsto_finsetSum _ fun i _ =>
      tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ =>
        ((hvQ_tendsto i a).mul (hvQ_tendsto i b)).mul tendsto_const_nhds
  have hrhs_tendsto : Tendsto (fun n : ℕ =>
      10 * ((rChi * Fintype.card H : ℕ) : ℝ) * D.betaVal * D.lamVal *
        (∑ i : Fin rChi, ∑ a : H, ((vQ n i a : ℝ) ^ 2)))
      atTop (nhds (10 * ((rChi * Fintype.card H : ℕ) : ℝ) * D.betaVal * D.lamVal *
        (∑ i : Fin rChi, ∑ a : H, (v i a) ^ 2))) :=
    tendsto_const_nhds.mul <| tendsto_finsetSum _ fun i _ =>
      tendsto_finsetSum _ fun a _ => (hvQ_tendsto i a).pow 2
  exact le_of_tendsto_of_tendsto hlhs_tendsto hrhs_tendsto
    (Filter.Eventually.of_forall fun n => D.hrel_bound (vQ n) (hvQ_ker n))

theorem prop_4_3_lower_bounds_proof :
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
      rChi ≤ homDim (charRep χ) (complexifyRep mwRepQ)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro H _ _ χ h_nonreal v
    exact realRegProj_gram_id χ h_nonreal v
  · intro MWQ _ _ _ r X D
    have hli : LinearIndependent ℚ X := by
      rw [Fintype.linearIndependent_iff]
      intro v hv
      have hrel := D.hrel_bound v hv
      set S : ℝ := ∑ i : Fin r, ((v i : ℝ) ^ 2)
      have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg _
      have hcoeff_lt : 10 * (r : ℝ) * D.betaVal * D.lamVal < D.cVal ^ 2 := by
        have h1 : 10 * (r : ℝ) * D.betaVal * D.lamVal < D.lamVal * D.lamVal :=
          mul_lt_mul_of_pos_right D.hlam_gt D.hlam_pos
        linarith [D.hc_ge]
      have hS_zero : S = 0 := by
        by_contra hne
        have hpos : 0 < S := lt_of_le_of_ne hS_nonneg (Ne.symm hne)
        have hlt := mul_lt_mul_of_pos_right hcoeff_lt hpos
        linarith
      intro i
      have hi0 : ((v i : ℝ) ^ 2) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (v j : ℝ)).mp hS_zero i (Finset.mem_univ i)
      have hvr : (v i : ℝ) = 0 := sq_eq_zero_iff.mp hi0
      exact_mod_cast hvr
    refine ⟨hli, ?_⟩
    simpa using hli.fintype_card_le_finrank
  · intro H MWQ _ _ _ _ _ mwRepQ χ rChi X D
    -- Build explicit intertwining maps Φ_i : charRep χ → complexifyRep mwRepQ
    let w : Fin rChi → ℂ ⊗[ℚ] MWQ := fun i =>
      ∑ a : H, (star (χ a : ℂ)) ⊗ₜ[ℚ] X i a
    have hw_equiv : ∀ (i : Fin rChi) (g : H),
        complexifyRep mwRepQ g (w i) = (χ g : ℂ) • w i := by
      intro i g
      simp only [w, map_sum, Finset.smul_sum]
      refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun a => ?_
      change LinearMap.baseChange ℂ (mwRepQ g) ((star (χ a : ℂ)) ⊗ₜ[ℚ] X i a) =
        (χ g : ℂ) • ((star (χ (g * a) : ℂ)) ⊗ₜ[ℚ] X i (g * a))
      rw [LinearMap.baseChange_tmul, TensorProduct.smul_tmul', smul_eq_mul]
      rw [D.h_equiv i a, D.h_equiv i (g * a)]
      have hmul : mwRepQ g (mwRepQ a (X i 1)) = mwRepQ (g * a) (X i 1) := by
        rw [map_mul, Module.End.mul_apply]
      rw [hmul]
      congr 1
      have hga : star (χ (g * a) : ℂ) = star (χ g : ℂ) * star (χ a : ℂ) := by
        rw [map_mul, Units.val_mul, star_mul']
      have hgg : (χ g : ℂ) * star (χ g : ℂ) = 1 := by
        rw [char_star_eq_inv, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
      rw [hga, ← mul_assoc, hgg, one_mul]
    let Φ : Fin rChi → Representation.IntertwiningMap (charRep χ) (complexifyRep mwRepQ) := fun i =>
      { toLinearMap := LinearMap.toSpanSingleton ℂ (ℂ ⊗[ℚ] MWQ) (w i)
        isIntertwining' := fun g => by
          ext
          simp only [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, one_smul, hw_equiv i g]
          change ((χ g : ℂ) • LinearMap.id) (1 : ℂ) • w i = (χ g : ℂ) • w i
          simp }
    have hli : LinearIndependent ℂ Φ := by
      rw [Fintype.linearIndependent_iff]
      intro α hα
      have hsum_w : ∑ i : Fin rChi, α i • w i = 0 := by
        let ev : Representation.IntertwiningMap (charRep χ) (complexifyRep mwRepQ) →ₗ[ℂ]
            ℂ ⊗[ℚ] MWQ :=
          { toFun := fun f => f (1 : ℂ)
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        have h1 := congr_arg ev hα
        rw [map_sum, map_zero] at h1
        simpa [ev, Φ] using h1
      -- Project via Re ⊗ id : ℂ ⊗[ℚ] MWQ →ₗ[ℚ] ℝ ⊗[ℚ] MWQ
      let reQ : ℂ →ₗ[ℚ] ℝ := Complex.reCLM.toLinearMap.restrictScalars ℚ
      let projR : ℂ ⊗[ℚ] MWQ →ₗ[ℚ] ℝ ⊗[ℚ] MWQ := TensorProduct.map reQ LinearMap.id
      let v : Fin rChi → H → ℝ := fun i a => (α i * star (χ a : ℂ)).re
      have hv_ker : (∑ i : Fin rChi, ∑ a : H, (v i a : ℝ) ⊗ₜ[ℚ] X i a : ℝ ⊗[ℚ] MWQ) = 0 := by
        have h0 : projR (∑ i : Fin rChi, α i • w i) = 0 := by rw [hsum_w, map_zero]
        rw [map_sum] at h0
        refine Eq.trans ?_ h0
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [w, Finset.smul_sum, map_sum, TensorProduct.smul_tmul', smul_eq_mul,
          projR, TensorProduct.map_tmul, LinearMap.id_apply, reQ, LinearMap.restrictScalars_apply,
          ContinuousLinearMap.coe_coe, Complex.reCLM_apply, v]
      have hrel := charRelation_real_kernel_ext D v hv_ker
      have hgram : ∑ i : Fin rChi, ∑ a : H, ∑ b : H,
          v i a * v i b * (χ (a⁻¹ * b) : ℂ).re =
          ((Fintype.card H : ℝ) / 2) * ∑ i : Fin rChi, ∑ a : H, (v i a) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [realRegProj_gram_id χ D.h_nonreal (v i)]
        congr 1
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [realRegProj_fixes_re_mul_star χ D.h_nonreal (α i) a]
      rw [hgram] at hrel
      set S : ℝ := ∑ i : Fin rChi, ∑ a : H, (v i a) ^ 2
      have hS_nonneg : 0 ≤ S :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun a _ => sq_nonneg _
      have hS_zero : S = 0 := by
        by_contra hne
        have hpos : 0 < S := lt_of_le_of_ne hS_nonneg (Ne.symm hne)
        have hlt := mul_lt_mul_of_pos_right D.h_thresh hpos
        linarith
      intro i
      have hi_sum0 : ∑ a : H, (v i a) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
          Finset.sum_nonneg fun a _ => sq_nonneg _).mp hS_zero i (Finset.mem_univ i)
      have hnorm0 : ((Fintype.card H : ℝ) / 2) * ‖α i‖ ^ 2 = 0 := by
        rw [← sum_sq_re_mul_star χ D.h_nonreal (α i)]
        exact hi_sum0
      have hH_pos : (0 : ℝ) < (Fintype.card H : ℝ) / 2 :=
        half_pos (Nat.cast_pos.mpr Fintype.card_pos)
      have hsq0 : ‖α i‖ ^ 2 = 0 := (mul_eq_zero.mp hnorm0).resolve_left (ne_of_gt hH_pos)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    unfold homDim
    simpa using hli.fintype_card_le_finrank

end BSDRankCM
