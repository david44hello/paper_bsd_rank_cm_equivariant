-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BSDRankCM.Defs.ExternalInputs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.StdBasis

@[expose] public section

namespace BSDRankCM

open scoped BigOperators RealInnerProductSpace TensorProduct
open Filter Topology

/-! ### Universal helper witnesses (upper comparison profile, degree-one counting, Frobenius equivariance) -/

private lemma fourPairProfileQ_quad (m : ℕ) (L₀ pStar : ℝ) (hL0 : L₀ ≠ 0) :
    fourPairProfileQ (fun x : ℝ => (((m : ℝ) / 2 : ℝ) : ℂ) * (x : ℂ) ^ 2) L₀ pStar =
      (m : ℝ) * (1 + pStar⁻¹) ^ 2 := by
  unfold fourPairProfileQ rectDiff
  have hre : ∀ a b c' d' : ℝ,
      ((((m : ℝ) / 2 : ℝ) : ℂ) * ((d' - a : ℝ) : ℂ) ^ 2 -
       (((m : ℝ) / 2 : ℝ) : ℂ) * ((c' - a : ℝ) : ℂ) ^ 2 -
       (((m : ℝ) / 2 : ℝ) : ℂ) * ((d' - b : ℝ) : ℂ) ^ 2 +
       (((m : ℝ) / 2 : ℝ) : ℂ) * ((c' - b : ℝ) : ℂ) ^ 2).re =
      (m : ℝ) * (b - a) * (d' - c') := fun a b c' d' => by
    have h1 : (((m : ℝ) / 2 : ℝ) : ℂ) * ((d' - a : ℝ) : ℂ) ^ 2 -
        (((m : ℝ) / 2 : ℝ) : ℂ) * ((c' - a : ℝ) : ℂ) ^ 2 -
        (((m : ℝ) / 2 : ℝ) : ℂ) * ((d' - b : ℝ) : ℂ) ^ 2 +
        (((m : ℝ) / 2 : ℝ) : ℂ) * ((c' - b : ℝ) : ℂ) ^ 2 =
        (((m : ℝ) * (b - a) * (d' - c') : ℝ) : ℂ) := by
      push_cast
      ring
    rw [h1, Complex.ofReal_re]
  simp only [hre]
  field_simp [hL0]
  ring

noncomputable def mkUpperComparisonProfileSelf (m : ℕ) : UpperComparisonProfileData m (m : ℤ) where
  T := fun x : ℝ => (((m : ℝ) / 2 : ℝ) : ℂ) * (x : ℂ) ^ 2
  cConst := 0
  errBound := 0
  herrBound_nonneg := le_rfl
  hT_expand := fun x => by simp
  L0 := fun _ k => (k : ℝ) + 1
  pStar := fun _ k => (k : ℝ) + 2
  errLeft := fun _ _ => 0
  errRight := fun _ _ => 0
  hL0_pos := fun _ k _ => by linarith [Nat.cast_nonneg (α := ℝ) k]
  hpStar_gt := fun _ k _ => by linarith [Nat.cast_nonneg (α := ℝ) k]
  hL0_top := fun _ _ => (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds
  hpStar_inv_zero := fun _ _ =>
    tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
  herrLeft_zero := fun _ _ => tendsto_const_nhds
  herrRight_zero := fun _ _ => tendsto_const_nhds
  hgain_profile := fun lam k hlam => by
    have hlam_pos : (0 : ℝ) < (lam : ℝ) := Nat.cast_pos.mpr hlam
    have hlam_ne : (lam : ℝ) ≠ 0 := ne_of_gt hlam_pos
    have hL0_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
    rw [fourPairProfileQ_quad m ((k : ℝ) + 1) ((k : ℝ) + 2) hL0_ne]
    have hexp_le1 : Real.exp (-(m : ℝ) / (lam : ℝ)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg m)) (le_of_lt hlam_pos)
    have hgain_ge1 : (1 : ℝ) ≤ upperGainFactor lam := by
      unfold upperGainFactor
      have hadd : 2 / (lam : ℝ) + 1 ≤ Real.exp (2 / (lam : ℝ)) :=
        Real.add_one_le_exp (2 / (lam : ℝ))
      have hsub : 2 / (lam : ℝ) ≤ Real.exp (2 / (lam : ℝ)) - 1 := by linarith
      have hmul := mul_le_mul_of_nonneg_left hsub (by positivity : (0 : ℝ) ≤ (lam : ℝ) / 2)
      have hcancel : (lam : ℝ) / 2 * (2 / (lam : ℝ)) = 1 := by field_simp [hlam_ne]
      linarith
    have hp_nonneg : (0 : ℝ) ≤ 1 + ((k : ℝ) + 2)⁻¹ := by positivity
    have hlhs : 2 * (m : ℝ) * Real.exp (-(m : ℝ) / (lam : ℝ)) * (1 + ((k : ℝ) + 2)⁻¹) ≤
        2 * (m : ℝ) * (1 + ((k : ℝ) + 2)⁻¹) := by
      have h1 : 2 * (m : ℝ) * Real.exp (-(m : ℝ) / (lam : ℝ)) ≤ 2 * (m : ℝ) := by
        have := mul_le_mul_of_nonneg_left hexp_le1 (by positivity : (0 : ℝ) ≤ 2 * (m : ℝ))
        linarith
      exact mul_le_mul_of_nonneg_right h1 hp_nonneg
    have hsq : 2 * (1 + ((k : ℝ) + 2)⁻¹) ≤ 1 + (1 + ((k : ℝ) + 2)⁻¹) ^ 2 := by
      nlinarith [sq_nonneg (((k : ℝ) + 2)⁻¹)]
    have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    nlinarith

noncomputable def trivialDegreeOneCountingData : DegreeOneCountingData where
  e := 1
  he_pos := le_rfl
  h := 1
  hh_pos := le_rfl
  Place := ℕ
  PlaceUp := Unit
  splitPlaces := fun x => Finset.range (Nat.floor x)
  fiber := fun _ => {()}
  resDeg := fun _ => 1
  hresDeg_pos := fun _ => le_rfl
  mass := fun _ => 1
  hmass_ub := fun _ => by norm_num
  hmass_higher_zero := fun _ h => by omega
  hmass_total := fun _ => by norm_num
  pi1P := id
  pi1Pa := id
  Li := id
  hP_count_ub := ⟨1, by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x _
    simp only [id_eq, Nat.cast_one, one_mul, Finset.card_range]
    exact le_of_lt (Nat.lt_floor_add_one x)⟩
  hPa_count_lb := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    simp [Nat.floor_le hx]
  hLi_top := tendsto_id
  hpi1P_asymp := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    simp [id_eq, div_self (ne_of_gt hx)]
  hpi1Pa_asymp := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    simp [id_eq, div_self (ne_of_gt hx)]

noncomputable def stdFunctionalEqOrderData1 : FunctionalEqOrderData where
  rChi := 1
  rConj := 1
  eps := -1
  heps_norm := by simp
  leadChi := 1
  leadConj := 1
  hleadChi_ne := one_ne_zero
  hleadConj_ne := one_ne_zero
  h_refl_match := ⟨fun _ => 0,
    Filter.Eventually.of_forall (fun x => by push_cast; ring),
    by simp⟩

def mkFrobEquivData {H MWQ : Type*} [Group H] [AddCommGroup MWQ] [Module ℚ MWQ]
    (mwRepQ : Representation ℚ H MWQ) {r : ℕ} (X0 : Fin r → MWQ) :
    FrobeniusEquivarianceData H r MWQ (fun a x => mwRepQ a x) where
  smul_one x := by simp
  smul_mul a b x := by rw [map_mul, Module.End.mul_apply]
  X i a := mwRepQ a (X0 i)
  gapAt _ _ := 0
  hgap_prop42 _ _ := by norm_num
  hsep_pencil i a hne := by
    exfalso
    apply hne
    simp [← Module.End.mul_apply, ← map_mul]

/-! ### Explicit quaternion actions on `EuclideanSpace ℝ (ι × Fin 4)` -/

def fin4Lift {ι : Type*} [Fintype ι]
    (T : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) :
    EuclideanSpace ℝ (ι × Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (ι × Fin 4) where
  toFun x := (WithLp.equiv 2 (ι × Fin 4 → ℝ)).symm fun p =>
    T (fun k => x (p.1, k)) p.2
  map_add' x y := by
    ext ⟨i, k⟩
    change T (fun j => x (i, j) + y (i, j)) k = T (fun j => x (i, j)) k + T (fun j => y (i, j)) k
    have hfun : (fun j => x (i, j) + y (i, j)) = (fun j => x (i, j)) + (fun j => y (i, j)) := rfl
    rw [hfun, map_add, Pi.add_apply]
  map_smul' c x := by
    ext ⟨i, k⟩
    change T (fun j => c * x (i, j)) k = c * T (fun j => x (i, j)) k
    have hfun : (fun j => c * x (i, j)) = c • (fun j => x (i, j)) := rfl
    rw [hfun, map_smul, Pi.smul_apply, smul_eq_mul]

private lemma fin4Lift_apply {ι : Type*} [Fintype ι]
    (T : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) (x : EuclideanSpace ℝ (ι × Fin 4)) (i : ι) (k : Fin 4) :
    fin4Lift T x (i, k) = T (fun j => x (i, j)) k := rfl

lemma fin4Lift_skew {ι : Type*} [Fintype ι]
    (T : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ))
    (hskew : ∀ u v : Fin 4 → ℝ, ∑ k : Fin 4, v k * T u k = -∑ k : Fin 4, T v k * u k)
    (x y : EuclideanSpace ℝ (ι × Fin 4)) :
    ⟪fin4Lift T x, y⟫ = -⟪x, fin4Lift T y⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_prod_type,
    fin4Lift_apply]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact hskew (fun k => x (i, k)) (fun k => y (i, k))

def qLeftI : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun v
    | 0 => -v 1
    | 1 => v 0
    | 2 => -v 3
    | 3 => v 2
  map_add' u v := by ext k; fin_cases k <;> simp <;> ring
  map_smul' c v := by ext k; fin_cases k <;> simp

def qLeftJ : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun v
    | 0 => -v 2
    | 1 => v 3
    | 2 => v 0
    | 3 => -v 1
  map_add' u v := by ext k; fin_cases k <;> simp <;> ring
  map_smul' c v := by ext k; fin_cases k <;> simp

def qLeftK : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun v
    | 0 => -v 3
    | 1 => -v 2
    | 2 => v 1
    | 3 => v 0
  map_add' u v := by ext k; fin_cases k <;> simp <;> ring
  map_smul' c v := by ext k; fin_cases k <;> simp

def qRightI : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun v
    | 0 => -v 1
    | 1 => v 0
    | 2 => v 3
    | 3 => -v 2
  map_add' u v := by ext k; fin_cases k <;> simp <;> ring
  map_smul' c v := by ext k; fin_cases k <;> simp

def qRightJ : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun v
    | 0 => -v 2
    | 1 => -v 3
    | 2 => v 0
    | 3 => v 1
  map_add' u v := by ext k; fin_cases k <;> simp <;> ring
  map_smul' c v := by ext k; fin_cases k <;> simp

def qRightK : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun v
    | 0 => -v 3
    | 1 => v 2
    | 2 => -v 1
    | 3 => v 0
  map_add' u v := by ext k; fin_cases k <;> simp <;> ring
  map_smul' c v := by ext k; fin_cases k <;> simp

def mkLeftQuatOps (ι : Type*) [Fintype ι] :
    QuatActionOps (EuclideanSpace ℝ (ι × Fin 4)) false where
  Iop := fin4Lift qLeftI
  Jop := fin4Lift qLeftJ
  Kop := fin4Lift qLeftK
  I_sq := by ext x ⟨i, k⟩; fin_cases k <;> simp [fin4Lift_apply, qLeftI]
  J_sq := by ext x ⟨i, k⟩; fin_cases k <;> simp [fin4Lift_apply, qLeftJ]
  K_sq := by ext x ⟨i, k⟩; fin_cases k <;> simp [fin4Lift_apply, qLeftK]
  IJ_eq := by ext x ⟨i, k⟩; fin_cases k <;> simp [fin4Lift_apply, qLeftI, qLeftJ, qLeftK]
  JK_eq := by ext x ⟨i, k⟩; fin_cases k <;> simp [fin4Lift_apply, qLeftI, qLeftJ, qLeftK]
  KI_eq := by ext x ⟨i, k⟩; fin_cases k <;> simp [fin4Lift_apply, qLeftI, qLeftJ, qLeftK]
  I_skew := fin4Lift_skew qLeftI fun u v => by simp [Fin.sum_univ_four, qLeftI]; ring
  J_skew := fin4Lift_skew qLeftJ fun u v => by simp [Fin.sum_univ_four, qLeftJ]; ring
  K_skew := fin4Lift_skew qLeftK fun u v => by simp [Fin.sum_univ_four, qLeftK]; ring

def mkRightQuatOps (ι : Type*) [Fintype ι] :
    QuatActionOps (EuclideanSpace ℝ (ι × Fin 4)) true where
  Iop := fin4Lift qRightI
  Jop := fin4Lift qRightJ
  Kop := fin4Lift qRightK
  I_sq := by ext x ⟨i, k⟩; fin_cases k <;> simp [fin4Lift_apply, qRightI]
  J_sq := by ext x ⟨i, k⟩; fin_cases k <;> simp [fin4Lift_apply, qRightJ]
  K_sq := by ext x ⟨i, k⟩; fin_cases k <;> simp [fin4Lift_apply, qRightK]
  IJ_eq := by ext x ⟨i, k⟩; fin_cases k <;> simp [fin4Lift_apply, qRightI, qRightJ, qRightK]
  JK_eq := by ext x ⟨i, k⟩; fin_cases k <;> simp [fin4Lift_apply, qRightI, qRightJ, qRightK]
  KI_eq := by ext x ⟨i, k⟩; fin_cases k <;> simp [fin4Lift_apply, qRightI, qRightJ, qRightK]
  I_skew := fin4Lift_skew qRightI fun u v => by simp [Fin.sum_univ_four, qRightI]; ring
  J_skew := fin4Lift_skew qRightJ fun u v => by simp [Fin.sum_univ_four, qRightJ]; ring
  K_skew := fin4Lift_skew qRightK fun u v => by simp [Fin.sum_univ_four, qRightK]; ring

/-! ### Explicit nonreal characters on `ZMod 4` and `ZMod 5` -/

noncomputable def zmod4Char : Multiplicative (ZMod 4) →* ℂˣ where
  toFun x := (Units.mk0 Complex.I Complex.I_ne_zero) ^ (Multiplicative.toAdd x).val
  map_one' := by simp
  map_mul' x y := by
    have h4 : (Units.mk0 Complex.I Complex.I_ne_zero) ^ (4 : ℕ) = 1 := by
      ext
      simp only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]
      calc Complex.I ^ (4 : ℕ) = (Complex.I ^ (2 : ℕ)) ^ (2 : ℕ) := by ring
        _ = (-1) ^ (2 : ℕ) := by rw [Complex.I_sq]
        _ = 1 := by norm_num
    have hval : (Multiplicative.toAdd (x * y)).val =
        ((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) % 4 := by
      simp [ZMod.val_add]
    rw [hval, ← pow_add]
    set n := (Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val
    conv_rhs => rw [← Nat.mod_add_div n 4, pow_add, pow_mul, h4, one_pow, mul_one]

lemma zmod4Char_nonreal : zmod4Char * zmod4Char ≠ 1 := by
  intro heq
  have h1 := congr_arg (fun f : Multiplicative (ZMod 4) →* ℂˣ =>
    (f (Multiplicative.ofAdd (1 : ZMod 4)) : ℂ)) heq
  have hval : (1 : ZMod 4).val = 1 := by decide
  simp only [MonoidHom.mul_apply, Units.val_mul, MonoidHom.one_apply, Units.val_one,
    zmod4Char, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, hval, pow_one,
    Units.val_mk0, Complex.I_mul_I] at h1
  norm_num at h1

noncomputable def zmod5Char : Multiplicative (ZMod 5) →* ℂˣ where
  toFun x :=
    (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / 5)) (Complex.exp_ne_zero _)) ^
      (Multiplicative.toAdd x).val
  map_one' := by simp
  map_mul' x y := by
    have h5 : (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / 5)) (Complex.exp_ne_zero _)) ^ (5 : ℕ) = 1 := by
      ext
      simp only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one, ← Complex.exp_nat_mul]
      have harg : (5 : ℕ) * (2 * Real.pi * Complex.I / 5) = 2 * Real.pi * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_two_pi_mul_I]
    have hval : (Multiplicative.toAdd (x * y)).val =
        ((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) % 5 := by
      simp [ZMod.val_add]
    rw [hval, ← pow_add]
    set n := (Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val
    conv_rhs => rw [← Nat.mod_add_div n 5, pow_add, pow_mul, h5, one_pow, mul_one]

lemma zmod5Char_nonreal : ¬ IsRealChar zmod5Char := by
  intro heq
  have h1 := congr_arg (fun f : Multiplicative (ZMod 5) →* ℂˣ =>
    ((f (Multiplicative.ofAdd (1 : ZMod 5)) : ℂ)).im) heq
  have hval : (1 : ZMod 5).val = 1 := by decide
  simp only [MonoidHom.mul_apply, Units.val_mul, MonoidHom.one_apply, Units.val_one,
    zmod5Char, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, hval, pow_one,
    Units.val_mk0, ← Complex.exp_add, Complex.one_im] at h1
  have harg : 2 * Real.pi * Complex.I / 5 + 2 * Real.pi * Complex.I / 5 =
      ((4 * Real.pi / 5 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_ofReal_mul_I_im] at h1
  have hsin_pos : 0 < Real.sin (4 * Real.pi / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  linarith

/-! ### Concrete direction spaces across all 4 Prop 3.1 branches -/

noncomputable def mkQuatBimoduleSpace (r : ℕ) : QuatBimoduleSpace r where
  W := EuclideanSpace ℝ (Fin r × Fin 4)
  leftOps := mkLeftQuatOps (Fin r)
  rightOps := mkRightQuatOps (Fin r)
  comm_II := by ext x ⟨i, k⟩; fin_cases k <;> simp [mkLeftQuatOps, mkRightQuatOps, fin4Lift_apply, qLeftI, qRightI]
  comm_IJ := by ext x ⟨i, k⟩; fin_cases k <;> simp [mkLeftQuatOps, mkRightQuatOps, fin4Lift_apply, qLeftI, qRightJ]
  comm_IK := by ext x ⟨i, k⟩; fin_cases k <;> simp [mkLeftQuatOps, mkRightQuatOps, fin4Lift_apply, qLeftI, qRightK]
  comm_JI := by ext x ⟨i, k⟩; fin_cases k <;> simp [mkLeftQuatOps, mkRightQuatOps, fin4Lift_apply, qLeftJ, qRightI]
  comm_JJ := by ext x ⟨i, k⟩; fin_cases k <;> simp [mkLeftQuatOps, mkRightQuatOps, fin4Lift_apply, qLeftJ, qRightJ]
  comm_JK := by ext x ⟨i, k⟩; fin_cases k <;> simp [mkLeftQuatOps, mkRightQuatOps, fin4Lift_apply, qLeftJ, qRightK]
  comm_KI := by ext x ⟨i, k⟩; fin_cases k <;> simp [mkLeftQuatOps, mkRightQuatOps, fin4Lift_apply, qLeftK, qRightI]
  comm_KJ := by ext x ⟨i, k⟩; fin_cases k <;> simp [mkLeftQuatOps, mkRightQuatOps, fin4Lift_apply, qLeftK, qRightJ]
  comm_KK := by ext x ⟨i, k⟩; fin_cases k <;> simp [mkLeftQuatOps, mkRightQuatOps, fin4Lift_apply, qLeftK, qRightK]
  dim_ge := by
    simp [finrank_euclideanSpace]
    omega

noncomputable def mkSplitCMCommonEntrySpace (r : ℕ) : SplitCMCommonEntrySpace r where
  W := EuclideanSpace ℝ (Fin r × Fin 4)
  leftOps := mkLeftQuatOps (Fin r)
  R_i := (mkRightQuatOps (Fin r)).Iop
  R_i_sq := (mkRightQuatOps (Fin r)).I_sq
  R_i_skew := (mkRightQuatOps (Fin r)).I_skew
  comm_LI := by ext x ⟨i, k⟩; fin_cases k <;> simp [mkLeftQuatOps, mkRightQuatOps, fin4Lift_apply, qLeftI, qRightI]
  comm_LJ := by ext x ⟨i, k⟩; fin_cases k <;> simp [mkLeftQuatOps, mkRightQuatOps, fin4Lift_apply, qLeftJ, qRightI]
  dim_ge := by
    simp [finrank_euclideanSpace]
    omega

/-- Rotation action on the `Fin 2` coordinate of `((Fin r × Fin 2) × Fin 4)` by `χ a ∈ U(1)`. -/
noncomputable def charRotOp {H : Type*} [Group H] (χ : H →* ℂˣ) (r : ℕ) (a : H) :
    EuclideanSpace ℝ ((Fin r × Fin 2) × Fin 4) →ₗ[ℝ]
    EuclideanSpace ℝ ((Fin r × Fin 2) × Fin 4) where
  toFun x := (WithLp.equiv 2 _).symm fun ⟨⟨i, b⟩, k⟩ =>
    match b with
    | 0 => (χ a : ℂ).re * x ((i, 0), k) - (χ a : ℂ).im * x ((i, 1), k)
    | 1 => (χ a : ℂ).im * x ((i, 0), k) + (χ a : ℂ).re * x ((i, 1), k)
  map_add' x y := by
    ext ⟨⟨i, b⟩, k⟩
    fin_cases b <;> simp <;> ring
  map_smul' c x := by
    ext ⟨⟨i, b⟩, k⟩
    fin_cases b <;> simp <;> ring

private lemma char_re_sq_add_im_sq {H : Type*} [Group H] [Fintype H]
    (χ : H →* ℂˣ) (a : H) :
    (χ a : ℂ).re ^ 2 + (χ a : ℂ).im ^ 2 = 1 := by
  have hpow : (χ a : ℂ) ^ Fintype.card H = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one, map_one, Units.val_one]
  have hnp : ‖(χ a : ℂ)‖ ^ Fintype.card H = 1 := by rw [← norm_pow, hpow, norm_one]
  have hpos : 0 < Fintype.card H := Fintype.card_pos_iff.mpr ⟨1⟩
  have hnorm1 : ‖(χ a : ℂ)‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg _) (Nat.ne_of_gt hpos)).mp hnp
  have hsq := Complex.sq_norm (χ a : ℂ)
  rw [hnorm1, one_pow] at hsq
  simpa [Complex.normSq_apply, sq] using hsq.symm

noncomputable def charRotHom {H : Type*} [Group H] (χ : H →* ℂˣ) (r : ℕ) :
    H →* (EuclideanSpace ℝ ((Fin r × Fin 2) × Fin 4) →ₗ[ℝ]
      EuclideanSpace ℝ ((Fin r × Fin 2) × Fin 4)) where
  toFun := charRotOp χ r
  map_one' := by
    ext x ⟨⟨i, b⟩, k⟩
    fin_cases b <;> simp [charRotOp]
  map_mul' a₁ a₂ := by
    ext x ⟨⟨i, b⟩, k⟩
    fin_cases b <;> simp [charRotOp, map_mul, Units.val_mul, Complex.mul_re, Complex.mul_im] <;> ring

lemma charRotHom_orth {H : Type*} [Group H] [Fintype H]
    (χ : H →* ℂˣ) (r : ℕ) (a : H)
    (x y : EuclideanSpace ℝ ((Fin r × Fin 2) × Fin 4)) :
    ⟪charRotHom χ r a x, charRotHom χ r a y⟫ = ⟪x, y⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  simp_rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Fin.sum_univ_two, charRotHom, MonoidHom.coe_mk, OneHom.coe_mk, charRotOp,
    LinearMap.coe_mk, AddHom.coe_mk, WithLp.equiv_symm_apply]
  have h1 := char_re_sq_add_im_sq χ a
  linear_combination (y ((i, 0), k) * x ((i, 0), k) + y ((i, 1), k) * x ((i, 1), k)) * h1

/-- Concrete `SplitCMMatrixSpace r` with `C_0 = Multiplicative (ZMod 4)`, `eta = zmod4Char`,
`E_ex = R_j` (`E_ex² = -I`, anticommuting with `R_i`), and `V` of dim `4 r` generating `W` via `C_0`. -/
noncomputable def mkSplitCMMatrixSpace (r : ℕ) : SplitCMMatrixSpace r :=
  let eIdx : Fin (4 * r) ≃ Fin r × Fin 4 :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; ring)).symm
  let stdBasis : OrthonormalBasis ((Fin r × Fin 2) × Fin 4) ℝ
      (EuclideanSpace ℝ ((Fin r × Fin 2) × Fin 4)) :=
    EuclideanSpace.basisFun ((Fin r × Fin 2) × Fin 4) ℝ
  let incl : Fin (4 * r) → (Fin r × Fin 2) × Fin 4 := fun ℓ => (( (eIdx ℓ).1, 0), (eIdx ℓ).2)
  { W := EuclideanSpace ℝ ((Fin r × Fin 2) × Fin 4)
    C0 := Multiplicative (ZMod 4)
    eta := zmod4Char
    heta_nonreal := zmod4Char_nonreal
    leftOps := mkLeftQuatOps (Fin r × Fin 2)
    actC0 := charRotHom zmod4Char r
    actC0_orth := charRotHom_orth zmod4Char r
    R_i := (mkRightQuatOps (Fin r × Fin 2)).Iop
    R_i_sq := (mkRightQuatOps (Fin r × Fin 2)).I_sq
    R_i_skew := (mkRightQuatOps (Fin r × Fin 2)).I_skew
    E_ex := (mkRightQuatOps (Fin r × Fin 2)).Jop
    E_ex_sq := (mkRightQuatOps (Fin r × Fin 2)).J_sq
    E_ex_isom := fun x y => by
      rw [(mkRightQuatOps (Fin r × Fin 2)).J_skew]
      have hsq : (mkRightQuatOps (Fin r × Fin 2)).Jop ((mkRightQuatOps (Fin r × Fin 2)).Jop y) = -y := by
        have := LinearMap.congr_fun (mkRightQuatOps (Fin r × Fin 2)).J_sq y
        simpa using this
      rw [hsq, inner_neg_right, neg_neg]
    comm_LI_C0 := fun c => by
      ext x ⟨⟨i, b⟩, k⟩
      fin_cases b <;> fin_cases k <;> simp [mkLeftQuatOps, fin4Lift_apply, qLeftI, charRotHom, charRotOp] <;> ring
    comm_LJ_C0 := fun c => by
      ext x ⟨⟨i, b⟩, k⟩
      fin_cases b <;> fin_cases k <;> simp [mkLeftQuatOps, fin4Lift_apply, qLeftJ, charRotHom, charRotOp] <;> ring
    comm_LI_Ri := by ext x ⟨⟨i, b⟩, k⟩; fin_cases k <;> simp [mkLeftQuatOps, mkRightQuatOps, fin4Lift_apply, qLeftI, qRightI]
    comm_LJ_Ri := by ext x ⟨⟨i, b⟩, k⟩; fin_cases k <;> simp [mkLeftQuatOps, mkRightQuatOps, fin4Lift_apply, qLeftJ, qRightI]
    comm_Ri_C0 := fun c => by
      ext x ⟨⟨i, b⟩, k⟩
      fin_cases b <;> fin_cases k <;> simp [mkRightQuatOps, fin4Lift_apply, qRightI, charRotHom, charRotOp] <;> ring
    comm_E_LI := by ext x ⟨⟨i, b⟩, k⟩; fin_cases k <;> simp [mkLeftQuatOps, mkRightQuatOps, fin4Lift_apply, qLeftI, qRightJ]
    comm_E_C0 := fun c => by
      ext x ⟨⟨i, b⟩, k⟩
      fin_cases b <;> fin_cases k <;> simp [mkRightQuatOps, fin4Lift_apply, qRightJ, charRotHom, charRotOp] <;> ring
    anticomm_E_Ri := by ext x ⟨⟨i, b⟩, k⟩; fin_cases k <;> simp [mkRightQuatOps, fin4Lift_apply, qRightI, qRightJ]
    vBasis := fun ℓ => stdBasis (incl ℓ)
    vBasis_orthonormal := stdBasis.orthonormal.comp incl (fun ℓ₁ ℓ₂ h => by
      have h1 : (eIdx ℓ₁).1 = (eIdx ℓ₂).1 := congr_arg (fun p => p.1.1) h
      have h2 : (eIdx ℓ₁).2 = (eIdx ℓ₂).2 := congr_arg (fun p => p.2) h
      exact eIdx.injective (Prod.ext h1 h2))
    compressed_trace := fun c => by
      have hsum : ∑ ℓ : Fin (4 * r), ⟪charRotHom zmod4Char r c (stdBasis (incl ℓ)), stdBasis (incl ℓ)⟫ =
          ∑ p : Fin r × Fin 4, ⟪charRotHom zmod4Char r c (stdBasis ((p.1, 0), p.2)), stdBasis ((p.1, 0), p.2)⟫ :=
        Fintype.sum_equiv eIdx _ _ fun _ => rfl
      rw [hsum]
      have hdiag : ∀ p : Fin r × Fin 4,
          ⟪charRotHom zmod4Char r c (stdBasis ((p.1, 0), p.2)), stdBasis ((p.1, 0), p.2)⟫ =
            (zmod4Char c : ℂ).re := by
        rintro ⟨i, k⟩
        rw [real_inner_comm]
        simp only [stdBasis, EuclideanSpace.basisFun_inner, charRotHom, MonoidHom.coe_mk,
          OneHom.coe_mk, charRotOp, LinearMap.coe_mk, AddHom.coe_mk, WithLp.equiv_symm_apply]
        simp [EuclideanSpace.basisFun_apply]
      simp_rw [hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul]
      push_cast
      ring
    generated_by_V := fun T hC0 _ _ _ _ hfix x => by
      have hT : T = LinearMap.id := by
        apply stdBasis.toBasis.ext
        rintro ⟨⟨i, b⟩, k⟩
        fin_cases b
        · have hℓ := hfix (eIdx.symm (i, k))
          simpa [incl, Equiv.apply_symm_apply] using hℓ
        · let c1 : Multiplicative (ZMod 4) := Multiplicative.ofAdd (1 : ZMod 4)
          have hrot : charRotHom zmod4Char r c1 (stdBasis ((i, 0), k)) = stdBasis ((i, 1), k) := by
            ext ⟨⟨i', b'⟩, k'⟩
            have hval : (1 : ZMod 4).val = 1 := by decide
            have hc1 : (zmod4Char c1 : ℂ) = Complex.I := by
              simp [c1, zmod4Char, hval]
            simp only [stdBasis, charRotHom, MonoidHom.coe_mk, OneHom.coe_mk, charRotOp,
              LinearMap.coe_mk, AddHom.coe_mk, WithLp.equiv_symm_apply, hc1,
              Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, add_zero,
              EuclideanSpace.basisFun_apply]
            fin_cases b' <;> simp [Prod.mk.injEq]
          have h0 : T (stdBasis ((i, 0), k)) = stdBasis ((i, 0), k) := by
            have hℓ := hfix (eIdx.symm (i, k))
            simpa [incl, Equiv.apply_symm_apply] using hℓ
          have hcomm := LinearMap.congr_fun (hC0 c1) (stdBasis ((i, 0), k))
          simp only [LinearMap.comp_apply, hrot, h0] at hcomm
          simpa [LinearMap.id_apply] using hcomm
      rw [hT, LinearMap.id_apply] }

noncomputable def mkCharBlockSpace {H : Type*} [Group H] [Fintype H]
    (χ : H →* ℂˣ) (h_nonreal : χ * χ ≠ 1) (rChi : ℕ) : CharBlockSpace χ rChi :=
  let eIdx : Fin (8 * rChi) ≃ (Fin rChi × Fin 2) × Fin 4 :=
    (Fintype.equivFinOfCardEq (by
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
      ring)).symm
  let stdBasis : OrthonormalBasis ((Fin rChi × Fin 2) × Fin 4) ℝ
      (EuclideanSpace ℝ ((Fin rChi × Fin 2) × Fin 4)) :=
    EuclideanSpace.basisFun ((Fin rChi × Fin 2) × Fin 4) ℝ
  { W := EuclideanSpace ℝ ((Fin rChi × Fin 2) × Fin 4)
    h_nonreal := h_nonreal
    leftOps := mkLeftQuatOps (Fin rChi × Fin 2)
    rightOps := mkRightQuatOps (Fin rChi × Fin 2)
    comm_II := by ext x ⟨⟨i, b⟩, k⟩; fin_cases k <;> simp [mkLeftQuatOps, mkRightQuatOps, fin4Lift_apply, qLeftI, qRightI]
    comm_IJ := by ext x ⟨⟨i, b⟩, k⟩; fin_cases k <;> simp [mkLeftQuatOps, mkRightQuatOps, fin4Lift_apply, qLeftI, qRightJ]
    comm_IK := by ext x ⟨⟨i, b⟩, k⟩; fin_cases k <;> simp [mkLeftQuatOps, mkRightQuatOps, fin4Lift_apply, qLeftI, qRightK]
    comm_JI := by ext x ⟨⟨i, b⟩, k⟩; fin_cases k <;> simp [mkLeftQuatOps, mkRightQuatOps, fin4Lift_apply, qLeftJ, qRightI]
    comm_JJ := by ext x ⟨⟨i, b⟩, k⟩; fin_cases k <;> simp [mkLeftQuatOps, mkRightQuatOps, fin4Lift_apply, qLeftJ, qRightJ]
    comm_JK := by ext x ⟨⟨i, b⟩, k⟩; fin_cases k <;> simp [mkLeftQuatOps, mkRightQuatOps, fin4Lift_apply, qLeftJ, qRightK]
    comm_KI := by ext x ⟨⟨i, b⟩, k⟩; fin_cases k <;> simp [mkLeftQuatOps, mkRightQuatOps, fin4Lift_apply, qLeftK, qRightI]
    comm_KJ := by ext x ⟨⟨i, b⟩, k⟩; fin_cases k <;> simp [mkLeftQuatOps, mkRightQuatOps, fin4Lift_apply, qLeftK, qRightJ]
    comm_KK := by ext x ⟨⟨i, b⟩, k⟩; fin_cases k <;> simp [mkLeftQuatOps, mkRightQuatOps, fin4Lift_apply, qLeftK, qRightK]
    actH := charRotHom χ rChi
    actH_orth := charRotHom_orth χ rChi
    comm_left_H := fun a => ⟨
      by ext x ⟨⟨i, b⟩, k⟩; fin_cases b <;> fin_cases k <;> simp [mkLeftQuatOps, fin4Lift_apply, qLeftI, charRotHom, charRotOp] <;> ring,
      by ext x ⟨⟨i, b⟩, k⟩; fin_cases b <;> fin_cases k <;> simp [mkLeftQuatOps, fin4Lift_apply, qLeftJ, charRotHom, charRotOp] <;> ring,
      by ext x ⟨⟨i, b⟩, k⟩; fin_cases b <;> fin_cases k <;> simp [mkLeftQuatOps, fin4Lift_apply, qLeftK, charRotHom, charRotOp] <;> ring⟩
    comm_right_H := fun a => ⟨
      by ext x ⟨⟨i, b⟩, k⟩; fin_cases b <;> fin_cases k <;> simp [mkRightQuatOps, fin4Lift_apply, qRightI, charRotHom, charRotOp] <;> ring,
      by ext x ⟨⟨i, b⟩, k⟩; fin_cases b <;> fin_cases k <;> simp [mkRightQuatOps, fin4Lift_apply, qRightJ, charRotHom, charRotOp] <;> ring,
      by ext x ⟨⟨i, b⟩, k⟩; fin_cases b <;> fin_cases k <;> simp [mkRightQuatOps, fin4Lift_apply, qRightK, charRotHom, charRotOp] <;> ring⟩
    vBasis := fun ℓ => stdBasis (eIdx ℓ)
    vBasis_orthonormal := stdBasis.orthonormal.comp eIdx eIdx.injective
    compressed_trace := fun a => by
      have hsum : ∑ ℓ : Fin (8 * rChi), ⟪charRotHom χ rChi a (stdBasis (eIdx ℓ)), stdBasis (eIdx ℓ)⟫ =
          ∑ p : (Fin rChi × Fin 2) × Fin 4, ⟪charRotHom χ rChi a (stdBasis p), stdBasis p⟫ :=
        Fintype.sum_equiv eIdx _ _ fun _ => rfl
      rw [hsum]
      have hdiag : ∀ p : (Fin rChi × Fin 2) × Fin 4,
          ⟪charRotHom χ rChi a (stdBasis p), stdBasis p⟫ = (χ a : ℂ).re := by
        rintro ⟨⟨i, b⟩, k⟩
        rw [real_inner_comm]
        simp only [stdBasis, EuclideanSpace.basisFun_inner, charRotHom, MonoidHom.coe_mk,
          OneHom.coe_mk, charRotOp, LinearMap.coe_mk, AddHom.coe_mk, WithLp.equiv_symm_apply]
        fin_cases b <;> simp [EuclideanSpace.basisFun_apply]
      simp_rw [hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul]
      push_cast
      ring
    generated_by_V := fun T _ _ _ hfix x => by
      have hT : T = LinearMap.id := by
        apply stdBasis.toBasis.ext
        intro p
        have hℓ := hfix (eIdx.symm p)
        simpa [Equiv.apply_symm_apply] using hℓ
      rw [hT, LinearMap.id_apply] }

/-! ### Standard `SharedFieldPointRealization` on `Fin r → ℚ` -/

noncomputable def stdSharedFieldPointRealization (r : ℕ) :
    SharedFieldPointRealization (Fin r → ℚ) r where
  GeomPoint := Fin r → ℚ
  mwSub := ⊤
  mwEquiv := Submodule.topEquiv.symm
  X i := Pi.single i (1 : ℚ)
  descentX _ := trivialDegreeOneCountingData
  descentY _ := trivialDegreeOneCountingData
  hdesc_mem _ _ _ := trivial
  rel _ :=
    { cVal := 1
      lamVal := 1
      betaVal := 0
      hbeta_nonneg := le_rfl
      hc_ge := le_rfl
      hlam_gt := by norm_num
      hlam_pos := by norm_num
      hrel_bound := fun v hv => by
        have hv0 : ∀ i : Fin r, v i = 0 := fun i => by
          have hi := congr_fun hv i
          simpa [Finset.sum_apply, Pi.single_apply] using hi
        simp [hv0] }

/-! ### Generic regular-representation `EquivariantGaloisBSDSystem` for any finite group `G` -/

def leftRegularFn (G : Type) [Group G] : Representation ℚ G (G → ℚ) where
  toFun g :=
    { toFun := fun f x => f (g⁻¹ * x)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by ext f x; simp
  map_mul' g₁ g₂ := by ext f x; simp [mul_assoc]

private lemma homDim_equiv_left {G W₁ W₂ V : Type*} [Group G]
    [AddCommGroup W₁] [Module ℂ W₁] [AddCommGroup W₂] [Module ℂ W₂]
    [AddCommGroup V] [Module ℂ V]
    {ρ₁ : Representation ℂ G W₁} {ρ₂ : Representation ℂ G W₂} {σ : Representation ℂ G V}
    (e : ρ₁.Equiv ρ₂) :
    homDim ρ₁ σ = homDim ρ₂ σ := by
  unfold homDim
  let eqv : Representation.IntertwiningMap ρ₁ σ ≃ₗ[ℂ] Representation.IntertwiningMap ρ₂ σ :=
    { toFun := fun f =>
        { toLinearMap := f.toLinearMap.comp e.symm.toLinearMap
          isIntertwining' := fun g => by
            ext x
            have h1 := LinearMap.congr_fun (e.symm.isIntertwining' g) x
            have h2 := LinearMap.congr_fun (f.isIntertwining' g) (e.symm.toLinearMap x)
            simp only [LinearMap.comp_apply] at h1 h2 ⊢
            exact (congr_arg f.toLinearMap h1).trans h2 }
      invFun := fun f =>
        { toLinearMap := f.toLinearMap.comp e.toLinearMap
          isIntertwining' := fun g => by
            ext x
            have h1 := LinearMap.congr_fun (e.isIntertwining' g) x
            have h2 := LinearMap.congr_fun (f.isIntertwining' g) (e.toLinearMap x)
            simp only [LinearMap.comp_apply] at h1 h2 ⊢
            exact (congr_arg f.toLinearMap h1).trans h2 }
      map_add' := fun _ _ => by ext x; rfl
      map_smul' := fun _ _ => by ext x; rfl
      left_inv := fun f => by ext x; simp
      right_inv := fun f => by ext x; simp }
  exact eqv.finrank_eq

private lemma homDim_prod_left {G W₁ W₂ V : Type*} [Group G]
    [AddCommGroup W₁] [Module ℂ W₁] [FiniteDimensional ℂ W₁]
    [AddCommGroup W₂] [Module ℂ W₂] [FiniteDimensional ℂ W₂]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ₁ : Representation ℂ G W₁) (ρ₂ : Representation ℂ G W₂) (σ : Representation ℂ G V) :
    homDim (ρ₁.prod ρ₂) σ = homDim ρ₁ σ + homDim ρ₂ σ := by
  unfold homDim
  let eqv : Representation.IntertwiningMap (ρ₁.prod ρ₂) σ ≃ₗ[ℂ]
      Representation.IntertwiningMap ρ₁ σ × Representation.IntertwiningMap ρ₂ σ :=
    { toFun := fun f =>
        ( { toLinearMap := f.toLinearMap.comp (LinearMap.inl ℂ W₁ W₂)
            isIntertwining' := fun g => by
              ext x
              have := LinearMap.congr_fun (f.isIntertwining' g) (x, 0)
              simpa [Representation.prod] using this },
          { toLinearMap := f.toLinearMap.comp (LinearMap.inr ℂ W₁ W₂)
            isIntertwining' := fun g => by
              ext y
              have := LinearMap.congr_fun (f.isIntertwining' g) (0, y)
              simpa [Representation.prod] using this } )
      invFun := fun p =>
        { toLinearMap := p.1.toLinearMap.coprod p.2.toLinearMap
          isIntertwining' := fun g => by
            ext x
            · have h1 := LinearMap.congr_fun (p.1.isIntertwining' g) x
              simpa [Representation.prod] using h1
            · have h2 := LinearMap.congr_fun (p.2.isIntertwining' g) x
              simpa [Representation.prod] using h2 }
      map_add' := fun _ _ => by ext x <;> rfl
      map_smul' := fun _ _ => by ext x <;> rfl
      left_inv := fun f => by ext x <;> simp
      right_inv := fun ⟨f₁, f₂⟩ => by ext x <;> simp }
  rw [eqv.finrank_eq, Module.finrank_prod]

lemma homDim_ind_eq_res {G W V : Type} [Group G] [Fintype G]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup V] [Module ℂ V]
    (A : Subgroup G) (ρ : Representation ℂ A W) (σ : Representation ℂ G V) :
    homDim (Representation.ind A.subtype ρ) σ = homDim ρ (σ.comp A.subtype) := by
  unfold homDim
  let e1 : Representation.IntertwiningMap (Representation.ind A.subtype ρ) σ ≃ₗ[ℂ]
      (Rep.ind A.subtype (Rep.of ρ) ⟶ Rep.of σ) :=
    { toFun := fun f => Rep.ofHom f
      invFun := fun f => f.hom
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e2 : (Rep.ind A.subtype (Rep.of ρ) ⟶ Rep.of σ) ≃ₗ[ℂ]
      (Rep.of ρ ⟶ Rep.res A.subtype (Rep.of σ)) :=
    Rep.indResHomEquiv A.subtype (Rep.of ρ) (Rep.of σ)
  let e3 : (Rep.of ρ ⟶ Rep.res A.subtype (Rep.of σ)) ≃ₗ[ℂ]
      Representation.IntertwiningMap ρ (σ.comp A.subtype) :=
    { toFun := fun f => f.hom
      invFun := fun f => Rep.ofHom f
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact ((e1.trans e2).trans e3).finrank_eq

/-- Standard `ℂ`-linear equivalence `ℂ ⊗[ℚ] (G → ℚ) ≃ₗ[ℂ] (G → ℂ)`. -/
private noncomputable def complexifyFnEquiv (G : Type) [Fintype G] [DecidableEq G] :
    (ℂ ⊗[ℚ] (G → ℚ)) ≃ₗ[ℂ] (G → ℂ) :=
  LinearEquiv.ofLinearMap
    (TensorProduct.AlgebraTensorModule.lift
      { toFun := fun z =>
          { toFun := fun f x => z * (f x : ℂ)
            map_add' := fun f₁ f₂ => by ext x; simp [mul_add]
            map_smul' := fun q f => by ext x; simp [Rat.smul_def]; ring }
        map_add' := fun z₁ z₂ => by ext f x; simp [add_mul]
        map_smul' := fun c z => by ext f x; simp [mul_assoc] })
    { toFun := fun φ => ∑ x : G, (φ x) ⊗ₜ[ℚ] Pi.single x (1 : ℚ)
      map_add' := fun φ₁ φ₂ => by
        simp only [Pi.add_apply, TensorProduct.add_tmul, Finset.sum_add_distrib]
      map_smul' := fun c φ => by
        simp only [Pi.smul_apply, smul_eq_mul, Finset.smul_sum, TensorProduct.smul_tmul',
          RingHom.id_apply] }
    (by
      apply LinearMap.ext
      intro φ
      ext x
      simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.coe_mk, AddHom.coe_mk,
        map_sum, TensorProduct.AlgebraTensorModule.lift_apply, TensorProduct.lift.tmul,
        Finset.sum_apply]
      trans (∑ c : G, if c = x then φ c else 0)
      · refine Finset.sum_congr rfl fun c _ => ?_
        by_cases h : c = x <;> simp [h]
      · simp)
    (by
      apply LinearMap.ext
      intro u
      induction u using TensorProduct.inductionOn with
      | tmul z f =>
        simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.coe_mk, AddHom.coe_mk,
          TensorProduct.AlgebraTensorModule.lift_apply, TensorProduct.lift.tmul]
        have hf : f = ∑ x : G, (f x) • Pi.single x (1 : ℚ) := by
          ext y
          simp [Finset.sum_apply, Pi.single_apply]
        conv_rhs => rw [hf, TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
        simp [Algebra.smul_def, mul_comm]
      | add u₁ u₂ hu₁ hu₂ =>
        simp only [map_add, LinearMap.id_apply] at hu₁ hu₂ ⊢
        rw [hu₁, hu₂])

private lemma complexifyFnEquiv_leftRegular (G : Type) [Group G] [Fintype G] [DecidableEq G]
    (g : G) (u : ℂ ⊗[ℚ] (G → ℚ)) (x : G) :
    complexifyFnEquiv G (complexifyRep (leftRegularFn G) g u) x =
      complexifyFnEquiv G u (g⁻¹ * x) := by
  induction u using TensorProduct.inductionOn with
  | tmul z f =>
    simp [complexifyFnEquiv, complexifyRep, leftRegularFn]
  | add u₁ u₂ hu₁ hu₂ =>
    simp [map_add, hu₁, hu₂]

/-- Right-coset decomposition `G ≃ H × (G ⧸ H)` via `x ↦ (x * s(x⁻¹), x⁻¹ H)` and `(a, q) ↦ a * s(q)⁻¹`. -/
noncomputable def rightCosetEquiv {G : Type} [Group G] (H : Subgroup G) :
    G ≃ H × (G ⧸ H) where
  toFun x :=
    let q : G ⧸ H := (x⁻¹ : G)
    let a : G := x * Quotient.out q
    have ha : a ∈ H := by
      have hrel : QuotientGroup.leftRel H (Quotient.out q) x⁻¹ :=
        Quotient.exact (Quotient.out_eq q)
      rw [QuotientGroup.leftRel_apply] at hrel
      have hinv : ((Quotient.out q)⁻¹ * x⁻¹)⁻¹ ∈ H := H.inv_mem hrel
      simpa [a, mul_inv_rev] using hinv
    (⟨a, ha⟩, q)
  invFun p := (p.1 : G) * (Quotient.out p.2)⁻¹
  left_inv x := by simp [mul_assoc]
  right_inv p := by
    rcases p with ⟨⟨a, ha⟩, q⟩
    have hq : (((a * (Quotient.out q)⁻¹)⁻¹ : G) : G ⧸ H) = q := by
      rw [mul_inv_rev, inv_inv]
      have hrel : QuotientGroup.leftRel H (Quotient.out q * a⁻¹) (Quotient.out q) := by
        rw [QuotientGroup.leftRel_apply]
        have : (Quotient.out q * a⁻¹)⁻¹ * Quotient.out q = a := by group
        rw [this]
        exact ha
      exact (Quotient.sound hrel).trans (Quotient.out_eq q)
    ext
    · dsimp only
      rw [hq]
      simp [mul_assoc]
    · exact hq

lemma homDim_charRep_leftRegular {G : Type} [Group G] [Fintype G]
    (H : Subgroup G) [Fintype H] (χ : H →* ℂˣ) :
    homDim (charRep χ) ((complexifyRep (leftRegularFn G)).comp H.subtype) = H.index := by
  classical
  unfold homDim
  let eC := complexifyFnEquiv G
  let eqvCos := rightCosetEquiv H
  let ψ : Representation.IntertwiningMap (charRep χ) ((complexifyRep (leftRegularFn G)).comp H.subtype) ≃ₗ[ℂ]
      (G ⧸ H → ℂ) :=
    { toFun := fun f q => eC (f (1 : ℂ)) (Quotient.out q)⁻¹
      map_add' := fun f₁ f₂ => by ext q; simp [map_add]
      map_smul' := fun c f => by ext q; simp [map_smul]
      invFun := fun c =>
        let φ : G → ℂ := fun x =>
          let p := eqvCos x
          ((χ p.1⁻¹ : ℂˣ) : ℂ) * c p.2
        { toLinearMap := LinearMap.toSpanSingleton ℂ (ℂ ⊗[ℚ] (G → ℚ)) (eC.symm φ)
          isIntertwining' := fun a => by
            ext
            simp only [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, one_smul]
            change ((χ a : ℂ) • LinearMap.id) (1 : ℂ) • eC.symm φ =
              complexifyRep (leftRegularFn G) (a : G) (eC.symm φ)
            simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, mul_one]
            apply eC.injective
            ext x
            rw [map_smul, eC.apply_symm_apply, complexifyFnEquiv_leftRegular, eC.apply_symm_apply]
            simp only [Pi.smul_apply, smul_eq_mul, φ]
            set p := eqvCos x with hp_def
            have hx_eq : x = (p.1 : G) * (Quotient.out p.2)⁻¹ := (eqvCos.left_inv x).symm
            have hax_eq : (a : G)⁻¹ * x = ((a⁻¹ * p.1 : H) : G) * (Quotient.out p.2)⁻¹ := by
              rw [hx_eq]
              simp [mul_assoc]
            have hp_ax : eqvCos ((a : G)⁻¹ * x) = (a⁻¹ * p.1, p.2) := by
              rw [hax_eq]
              exact eqvCos.right_inv (a⁻¹ * p.1, p.2)
            rw [hp_ax]
            simp only [mul_inv_rev, inv_inv, map_mul, Units.val_mul]
            ring }
      left_inv := fun f => by
        ext
        simp only [LinearMap.toSpanSingleton_apply, one_smul]
        apply eC.injective
        ext x
        rw [eC.apply_symm_apply]
        set p := eqvCos x with hp_def
        have hx_eq : x = (p.1 : G) * (Quotient.out p.2)⁻¹ := (eqvCos.left_inv x).symm
        have hf := LinearMap.congr_fun (f.isIntertwining' p.1⁻¹) (1 : ℂ)
        simp only [LinearMap.comp_apply] at hf
        have hstep : eC (f (charRep χ p.1⁻¹ (1 : ℂ))) (Quotient.out p.2)⁻¹ =
            eC (complexifyRep (leftRegularFn G) (p.1⁻¹ : G) (f 1)) (Quotient.out p.2)⁻¹ :=
          congr_arg (fun u => eC u (Quotient.out p.2)⁻¹) hf
        rw [complexifyFnEquiv_leftRegular] at hstep
        have hinv_x : (p.1 : G)⁻¹⁻¹ * (Quotient.out p.2)⁻¹ = x := by
          rw [inv_inv]
          exact hx_eq.symm
        rw [hinv_x] at hstep
        have hchar : charRep χ p.1⁻¹ (1 : ℂ) = ((χ p.1⁻¹ : ℂˣ) : ℂ) := by
          simp [charRep]
        rw [hchar] at hstep
        have hsmul : f ((χ p.1⁻¹ : ℂˣ) : ℂ) = ((χ p.1⁻¹ : ℂˣ) : ℂ) • f (1 : ℂ) := by
          simpa using map_smul f.toLinearMap ((χ p.1⁻¹ : ℂˣ) : ℂ) (1 : ℂ)
        rw [hsmul, map_smul, Pi.smul_apply, smul_eq_mul] at hstep
        exact hstep
      right_inv := fun c => by
        ext q
        change eC ((1 : ℂ) • eC.symm (fun x => ((χ (eqvCos x).1⁻¹ : ℂˣ) : ℂ) * c (eqvCos x).2))
          (Quotient.out q)⁻¹ = c q
        rw [one_smul, eC.apply_symm_apply]
        have hq_inv : eqvCos (Quotient.out q)⁻¹ = (1, q) := by
          have : (Quotient.out q)⁻¹ = ((1 : H) : G) * (Quotient.out q)⁻¹ := by simp
          rw [this]
          exact eqvCos.right_inv (1, q)
        rw [hq_inv]
        simp }
  rw [ψ.finrank_eq, Module.finrank_pi, Subgroup.index_eq_card]
  exact Nat.card_eq_fintype_card.symm

private lemma homDim_charRep_leftRegular_full {G : Type} [Group G] [Fintype G]
    (χ : G →* ℂˣ) :
    homDim (charRep χ) (complexifyRep (leftRegularFn G)) = 1 := by
  classical
  have h1 : homDim (charRep χ) (complexifyRep (leftRegularFn G)) =
      homDim (charRep (χ.comp (⊤ : Subgroup G).subtype))
        ((complexifyRep (leftRegularFn G)).comp (⊤ : Subgroup G).subtype) := by
    unfold homDim
    let eqv : Representation.IntertwiningMap (charRep χ) (complexifyRep (leftRegularFn G)) ≃ₗ[ℂ]
        Representation.IntertwiningMap (charRep (χ.comp (⊤ : Subgroup G).subtype))
          ((complexifyRep (leftRegularFn G)).comp (⊤ : Subgroup G).subtype) :=
      { toFun := fun f =>
          { toLinearMap := f.toLinearMap
            isIntertwining' := fun g => f.isIntertwining' g.1 }
        invFun := fun f =>
          { toLinearMap := f.toLinearMap
            isIntertwining' := fun g => f.isIntertwining' ⟨g, trivial⟩ }
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact eqv.finrank_eq
  rw [h1, homDim_charRep_leftRegular]
  exact Subgroup.index_top

noncomputable def mkRegularSharedCharRealization {G : Type} [Group G] [Fintype G]
    (H : Subgroup G) [Fintype H] (χ : H →* ℂˣ) (h_nonreal : χ * χ ≠ 1)
    {rChi : ℕ} (hr : rChi = H.index) :
    SharedCharPointRealization ((leftRegularFn G).comp H.subtype) χ rChi := by
  classical
  have hcard : Fintype.card (G ⧸ H) = rChi := by
    rw [hr, Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  let eQ : Fin rChi ≃ G ⧸ H := (Fintype.equivFinOfCardEq hcard).symm
  let eqvCos := rightCosetEquiv H
  let X0 : Fin rChi → (G → ℚ) := fun i => Pi.single (Quotient.out (eQ i))⁻¹ (1 : ℚ)
  let X : Fin rChi → H → (G → ℚ) := fun i a =>
    Pi.single ((a : G) * (Quotient.out (eQ i))⁻¹) (1 : ℚ)
  have hX_equiv : ∀ (i : Fin rChi) (a : H), X i a = leftRegularFn G (a : G) (X0 i) := by
    intro i a
    ext x
    show (Pi.single ((a : G) * (Quotient.out (eQ i))⁻¹) (1 : ℚ) : G → ℚ) x =
      (Pi.single (Quotient.out (eQ i))⁻¹ (1 : ℚ) : G → ℚ) ((a : G)⁻¹ * x)
    simp only [Pi.single_apply]
    by_cases h : x = (a : G) * (Quotient.out (eQ i))⁻¹
    · subst h; simp
    · have h' : (a : G)⁻¹ * x ≠ (Quotient.out (eQ i))⁻¹ := fun heq =>
        h (by calc x = (a : G) * ((a : G)⁻¹ * x) := by group
          _ = (a : G) * (Quotient.out (eQ i))⁻¹ := by rw [heq])
      simp [h, h']
  have hX_eq_frob : (mkFrobEquivData ((leftRegularFn G).comp H.subtype) X0).X = X := by
    funext i a
    exact (hX_equiv i a).symm
  exact
    { GeomPoint := G → ℚ
      galAct := (leftRegularFn G).comp H.subtype
      mwSub := ⊤
      mwEquiv := Submodule.topEquiv.symm
      hmwEquiv_gal := fun _ _ => rfl
      X := X
      descentX := fun _ _ => trivialDegreeOneCountingData
      descentY := fun _ _ => trivialDegreeOneCountingData
      hdesc_mem := fun _ _ _ _ => trivial
      frob := mkFrobEquivData ((leftRegularFn G).comp H.subtype) X0
      hfrob_X := hX_eq_frob
      rel := fun _ _ =>
        { h_nonreal := h_nonreal
          h_equiv := fun i a => by
            change X i a = leftRegularFn G (a : G) (X i 1)
            rw [hX_equiv i a, hX_equiv i 1]
            simp
          cVal := 1
          lamVal := 1
          betaVal := 0
          hbeta_nonneg := le_rfl
          hlam_pos := by norm_num
          h_thresh := by
            have hpos : (0 : ℝ) < (Fintype.card H : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
            linarith
          hrel_bound := fun v hv => by
            have hinj : ∀ (i j : Fin rChi) (a b : H),
                ((a : G) * (Quotient.out (eQ i))⁻¹ = (b : G) * (Quotient.out (eQ j))⁻¹) ↔
                (j = i ∧ b = a) := fun i j a b => by
              constructor
              · intro heq
                have hp := congr_arg eqvCos heq
                have hp1 : eqvCos ((a : G) * (Quotient.out (eQ i))⁻¹) = (a, eQ i) :=
                  eqvCos.right_inv (a, eQ i)
                have hp2 : eqvCos ((b : G) * (Quotient.out (eQ j))⁻¹) = (b, eQ j) :=
                  eqvCos.right_inv (b, eQ j)
                rw [hp1, hp2] at hp
                have hpair := Prod.mk.inj hp
                exact ⟨(eQ.injective hpair.2).symm, hpair.1.symm⟩
              · rintro ⟨rfl, rfl⟩; rfl
            have hv0 : ∀ (i : Fin rChi) (a : H), v i a = 0 := fun i a => by
              have h0 := congr_fun hv ((a : G) * (Quotient.out (eQ i))⁻¹)
              simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
              have hsum_eq : (∑ j : Fin rChi, ∑ b : H,
                  v j b * (X j b ((a : G) * (Quotient.out (eQ i))⁻¹))) = v i a := by
                trans (∑ j : Fin rChi, if j = i then v i a else 0)
                · refine Finset.sum_congr rfl fun j _ => ?_
                  by_cases hj : j = i
                  · subst hj
                    simp only [↓reduceIte]
                    trans (∑ b : H, if b = a then v j a else 0)
                    · refine Finset.sum_congr rfl fun b _ => ?_
                      simp only [X, Pi.single_apply, hinj j j a b]
                      by_cases hb : b = a <;> simp [hb]
                    · simp
                  · simp only [hj, ↓reduceIte]
                    refine Finset.sum_eq_zero fun b _ => ?_
                    have hne : (a : G) * (Quotient.out (eQ i))⁻¹ ≠
                        (b : G) * (Quotient.out (eQ j))⁻¹ :=
                      fun h => hj ((hinj i j a b).mp h).1
                    simp [X, hne]
                · simp
              exact hsum_eq.symm.trans h0
            simp [hv0] } }

/-- Generic `EquivariantGaloisBSDSystem` on ANY finite group `G` (`N = ⊥`, regular `MWQ = G → ℚ`).
Exercises BOTH real and nonreal cyclic character inputs with `r_χ = H.index ≥ 1`! -/
noncomputable def mkRegularEquivariantSystem (G : Type) [Group G] [Fintype G] :
    EquivariantGaloisBSDSystem where
  G := G
  N := ⊥
  hN_normal := inferInstance
  hN_abelian := fun x hx y hy => by
    rw [Subgroup.mem_bot.mp hx, Subgroup.mem_bot.mp hy]
  MWQ := G → ℚ
  mwRepQ := leftRegularFn G
  ordLRep := fun {_ _ _ _} ρ => (homDim ρ (complexifyRep (leftRegularFn G)) : ℤ)
  ordL_intermediate := fun A {_ _ _ _} ρ =>
    (homDim (Representation.ind A.subtype ρ) (complexifyRep (leftRegularFn G)) : ℤ)
  ordLRep_iso := fun {_ _ _ _ _ _ _ _ _ _} e => by
    exact_mod_cast homDim_equiv_left (σ := complexifyRep (leftRegularFn G)) e
  ordLRep_prod := fun {_ _ _ _ _ _ _ _} ρ₁ ρ₂ => by
    exact_mod_cast homDim_prod_left ρ₁ ρ₂ (complexifyRep (leftRegularFn G))
  ordL_intermediate_eq_ind := fun _ {_ _ _ _} _ => rfl
  ordLRep_nonneg := fun {_ _ _ _} _ => Int.natCast_nonneg _
  upper_P := by
    have htriv : homDim (Representation.ind (⊥ : Subgroup G).subtype
        (Representation.trivial ℂ (⊥ : Subgroup G) ℂ))
        (complexifyRep (leftRegularFn G)) = Fintype.card G := by
      have hchar1 : Representation.trivial ℂ (⊥ : Subgroup G) ℂ =
          charRep (1 : (⊥ : Subgroup G) →* ℂˣ) := by
        ext a
        simp [charRep, Representation.trivial]
      rw [hchar1, homDim_ind_eq_res, homDim_charRep_leftRegular]
      simp [Subgroup.index_bot, Nat.card_eq_fintype_card]
    rw [htriv, Module.finrank_pi]
    exact mkUpperComparisonProfileSelf (Fintype.card G)
  cyclicRealInput := fun H _ _ χ hreal _ =>
    let rChi : ℕ := (homDim (Representation.ind H.subtype (charRep χ))
      (complexifyRep (leftRegularFn G)))
    { h_real := hreal
      TwistMWQ := Fin rChi → ℚ
      twist_rk_eq := by
        rw [Module.finrank_pi, Fintype.card_fin]
        exact homDim_ind_eq_res H (charRep χ) (complexifyRep (leftRegularFn G))
      dirSpace := mkQuatBimoduleSpace rChi
      pointsFromAxes := fun _ => stdSharedFieldPointRealization rChi }
  cyclicNonrealInput := fun H _ _ χ hnonreal _ =>
    let rChi : ℕ := (homDim (Representation.ind H.subtype (charRep χ))
      (complexifyRep (leftRegularFn G)))
    have hr : rChi = H.index := by
      dsimp only [rChi]
      rw [homDim_ind_eq_res, homDim_charRep_leftRegular]
    { h_nonreal := hnonreal
      dirSpace := mkCharBlockSpace χ hnonreal rChi
      pointsFromAxes := fun _ => mkRegularSharedCharRealization H χ hnonreal hr }

/-! ### Explicit CM-curve data across ALL 5 branches -/

noncomputable def cmDataRankZero : CMCurveData where
  MWQ := Fin 0 → ℚ
  ordL := 0
  hordL_nonneg := le_rfl
  upper_F := by simpa using mkUpperComparisonProfileSelf 0
  branch := fun h => absurd h (lt_irrefl 0)

noncomputable def cmDataNonsplitR1 : CMCurveData where
  MWQ := Fin 1 → ℚ
  ordL := 1
  hordL_nonneg := by norm_num
  upper_F := by simpa using mkUpperComparisonProfileSelf 1
  branch := fun _ =>
    .nonsplit (mkQuatBimoduleSpace 1) (fun _ => stdSharedFieldPointRealization 1)

noncomputable def cmDataSplitCommonR2 : CMCurveData where
  MWQ := Fin 2 → ℚ
  ordL := 2
  hordL_nonneg := by norm_num
  upper_F := by simpa using mkUpperComparisonProfileSelf 2
  branch := fun _ =>
    .splitCommon stdFunctionalEqOrderData1 rfl (mkSplitCMCommonEntrySpace 2)
      (fun _ => stdSharedFieldPointRealization 2)

noncomputable def cmDataSplitMatrixR2 : CMCurveData where
  MWQ := Fin 2 → ℚ
  ordL := 2
  hordL_nonneg := by norm_num
  upper_F := by simpa using mkUpperComparisonProfileSelf 2
  branch := fun _ =>
    .splitMatrix stdFunctionalEqOrderData1 rfl (mkSplitCMMatrixSpace 2)
      (fun _ => stdSharedFieldPointRealization 2)

/-- Nonnormal order-2 subgroup of `S_3 = Equiv.Perm (Fin 3)` generated by `(0 1)`. -/
def s3NonnormalSubgroup : Subgroup (Equiv.Perm (Fin 3)) :=
  Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)

private lemma s3NonnormalSubgroup_not_normal : ¬ s3NonnormalSubgroup.Normal := by
  intro hnorm
  have hmem : Equiv.swap (0 : Fin 3) 1 ∈ s3NonnormalSubgroup :=
    Subgroup.mem_zpowers (Equiv.swap (0 : Fin 3) 1)
  have hconj : Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1 *
      (Equiv.swap (1 : Fin 3) 2)⁻¹ ∈ s3NonnormalSubgroup :=
    hnorm.conj_mem _ hmem _
  -- Every element of ⟨(0 1)⟩ fixes 2 : Fin 3
  have hfix2 : ∀ g ∈ s3NonnormalSubgroup, g 2 = 2 := by
    intro g hg
    rcases Subgroup.mem_zpowers_iff.mp hg with ⟨n, rfl⟩
    have hpow : ∀ k : ℕ, ((Equiv.swap (0 : Fin 3) 1) ^ k) 2 = 2 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        have hswap2 : (Equiv.swap (0 : Fin 3) 1) 2 = 2 := by decide
        rw [pow_succ, Equiv.Perm.mul_apply, hswap2, ih]
    cases n with
    | ofNat k => exact hpow k
    | negSucc k =>
      have hinv : (Equiv.swap (0 : Fin 3) 1)⁻¹ = Equiv.swap (0 : Fin 3) 1 := Equiv.symm_swap 0 1
      rw [zpow_negSucc, ← inv_pow, hinv]
      exact hpow (k + 1)
  have h2 := hfix2 _ hconj
  revert h2
  decide

/-! ### Main non-vacuity theorem matching `Paper/Statements.lean` (Round 2) -/

theorem systems_nonvacuous_proof :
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
        0 < S.ordL_intermediate A (Representation.trivial ℂ A ℂ)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨cmDataRankZero, rfl, by
      change Module.finrank ℚ (Fin 0 → ℚ) = 0
      rw [Module.finrank_pi, Fintype.card_fin]⟩
  · exact ⟨cmDataNonsplitR1, by change (0 : ℤ) < 1; norm_num, mkQuatBimoduleSpace 1,
      (fun _ => stdSharedFieldPointRealization 1), rfl,
      by change Module.finrank ℚ (Fin 1 → ℚ) = 1; rw [Module.finrank_pi, Fintype.card_fin], rfl⟩
  · exact ⟨cmDataSplitCommonR2, by change (0 : ℤ) < 2; norm_num, stdFunctionalEqOrderData1, rfl,
      mkSplitCMCommonEntrySpace 2, (fun _ => stdSharedFieldPointRealization 2), rfl,
      by change Module.finrank ℚ (Fin 2 → ℚ) = 2; rw [Module.finrank_pi, Fintype.card_fin], rfl⟩
  · exact ⟨cmDataSplitMatrixR2, by change (0 : ℤ) < 2; norm_num, stdFunctionalEqOrderData1, rfl,
      mkSplitCMMatrixSpace 2, (fun _ => stdSharedFieldPointRealization 2), rfl,
      by change Module.finrank ℚ (Fin 2 → ℚ) = 2; rw [Module.finrank_pi, Fintype.card_fin], rfl⟩
  · refine ⟨mkRegularEquivariantSystem PUnit, show Subsingleton PUnit from inferInstance, ?_, ?_⟩
    · change (homDim (Representation.trivial ℂ PUnit ℂ)
        (complexifyRep (leftRegularFn PUnit)) : ℤ) = 1
      have hchar1 : Representation.trivial ℂ PUnit ℂ = charRep (1 : PUnit →* ℂˣ) := by
        ext a; simp [charRep, Representation.trivial]
      rw [hchar1, homDim_charRep_leftRegular_full]
      rfl
    · change Module.finrank ℚ (PUnit → ℚ) = 1
      rw [Module.finrank_pi]
      decide
  · refine ⟨mkRegularEquivariantSystem (Multiplicative (ZMod 5)), ⟨MulEquiv.refl _⟩,
      zmod5Char, zmod5Char_nonreal, ?_⟩
    change 0 < (homDim (charRep zmod5Char)
      (complexifyRep (leftRegularFn (Multiplicative (ZMod 5)))) : ℤ)
    rw [homDim_charRep_leftRegular_full]
    norm_num
  · refine ⟨mkRegularEquivariantSystem (Equiv.Perm (Fin 3)), ⟨MulEquiv.refl _⟩, rfl,
      s3NonnormalSubgroup, s3NonnormalSubgroup_not_normal, ?_⟩
    change 0 < (homDim (Representation.ind s3NonnormalSubgroup.subtype
      (Representation.trivial ℂ s3NonnormalSubgroup ℂ))
      (complexifyRep (leftRegularFn (Equiv.Perm (Fin 3)))) : ℤ)
    have hchar1 : Representation.trivial ℂ s3NonnormalSubgroup ℂ =
        charRep (1 : s3NonnormalSubgroup →* ℂˣ) := by
      ext a; simp [charRep, Representation.trivial]
    let _ : Fintype s3NonnormalSubgroup := Fintype.ofFinite _
    rw [hchar1, homDim_ind_eq_res, homDim_charRep_leftRegular]
    have hpos : 0 < s3NonnormalSubgroup.index := by
      rw [Subgroup.index_eq_card]
      exact Nat.card_pos
    exact_mod_cast hpos

end BSDRankCM
