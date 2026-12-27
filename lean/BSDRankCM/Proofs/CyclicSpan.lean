-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BSDRankCM.Defs.CyclicSpan
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

namespace BSDRankCM

open scoped BigOperators

/-! ### Section 5: Frobenius Reciprocity, Cyclic Fourier Inversion & Cyclic-Induced Span -/

/-- Frobenius reciprocity for the normalized class-function inner product:
`⟨f, indChar A ψ⟩_G = ⟨f|_A, ψ⟩_A`. -/
theorem frobenius_reciprocity_classInner {G : Type*} [Group G] [Fintype G]
    (A : Subgroup G) [Fintype A] [DecidablePred (· ∈ A)]
    (f : ClassFunc G) (ψ : A → ℂ) :
    classInner (f : G → ℂ) (indChar A ψ) = classInner (fun a : A => (f : G → ℂ) a) ψ := by
  unfold classInner indChar
  have hGne : (Fintype.card G : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  calc
    (Fintype.card G : ℂ)⁻¹ *
        ∑ g : G, star ((f : G → ℂ) g) *
          ((Fintype.card A : ℂ)⁻¹ * ∑ x : G, if hx : x * g * x⁻¹ ∈ A then ψ ⟨x * g * x⁻¹, hx⟩ else 0)
      = (Fintype.card A : ℂ)⁻¹ * (Fintype.card G : ℂ)⁻¹ *
          ∑ g : G, ∑ x : G, star ((f : G → ℂ) g) *
            (if hx : x * g * x⁻¹ ∈ A then ψ ⟨x * g * x⁻¹, hx⟩ else 0) := by
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun x _ => by ring
    _ = (Fintype.card A : ℂ)⁻¹ * (Fintype.card G : ℂ)⁻¹ *
          ∑ x : G, ∑ g : G, star ((f : G → ℂ) g) *
            (if hx : x * g * x⁻¹ ∈ A then ψ ⟨x * g * x⁻¹, hx⟩ else 0) := by
          rw [Finset.sum_comm]
    _ = (Fintype.card A : ℂ)⁻¹ * (Fintype.card G : ℂ)⁻¹ *
          ∑ x : G, ∑ u : G, if hu : u ∈ A then star ((f : G → ℂ) u) * ψ ⟨u, hu⟩ else 0 := by
          congr 1
          refine Finset.sum_congr rfl fun x _ => ?_
          let e : G ≃ G :=
            { toFun := fun g => x * g * x⁻¹
              invFun := fun u => x⁻¹ * u * x
              left_inv := fun g => by group
              right_inv := fun u => by group }
          refine Fintype.sum_equiv e _ _ fun g => ?_
          have hfconj : (f : G → ℂ) (x * g * x⁻¹) = (f : G → ℂ) g := f.2 g x
          change star ((f : G → ℂ) g) *
              (if hx : x * g * x⁻¹ ∈ A then ψ ⟨x * g * x⁻¹, hx⟩ else 0) =
            if hu : x * g * x⁻¹ ∈ A then star ((f : G → ℂ) (x * g * x⁻¹)) * ψ ⟨x * g * x⁻¹, hu⟩
            else 0
          rw [hfconj]
          split_ifs <;> simp
    _ = (Fintype.card A : ℂ)⁻¹ *
          ∑ u : G, if hu : u ∈ A then star ((f : G → ℂ) u) * ψ ⟨u, hu⟩ else 0 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          field_simp [hGne]
    _ = (Fintype.card A : ℂ)⁻¹ * ∑ a : A, star ((f : G → ℂ) a) * ψ a := by
          congr 1
          have hsub :
              (∑ u : G, if hu : u ∈ A then star ((f : G → ℂ) u) * ψ ⟨u, hu⟩ else 0) =
                ∑ u ∈ Finset.univ.filter (· ∈ A),
                  if hu : u ∈ A then star ((f : G → ℂ) u) * ψ ⟨u, hu⟩ else 0 := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) fun u _ hu => ?_
            have hnot : u ∉ A := fun hA => hu (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hA⟩)
            simp [hnot]
          rw [hsub]
          symm
          refine Finset.sum_bij (fun a _ => (a : G)) ?_ ?_ ?_ ?_
          · intro a _; simp [a.2]
          · intro a₁ _ a₂ _ h; exact Subtype.ext h
          · intro u hu
            have huA : u ∈ A := (Finset.mem_filter.mp hu).2
            exact ⟨⟨u, huA⟩, Finset.mem_univ _, rfl⟩
          · intro a _
            simp [a.2]

/-- Explicit `ℂ`-linear Frobenius reciprocity isomorphism on `Representation.IntertwiningMap`:
`IntertwiningMap (ind A.subtype ρ) σ ≃ₗ[ℂ] IntertwiningMap ρ (σ.comp A.subtype)`. -/
noncomputable def frobeniusIntertwiningEquiv {G W V : Type*} [Group G]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup V] [Module ℂ V]
    (A : Subgroup G) (ρ : Representation ℂ A W) (σ : Representation ℂ G V) :
    Representation.IntertwiningMap (Representation.ind A.subtype ρ) σ ≃ₗ[ℂ]
      Representation.IntertwiningMap ρ (σ.comp A.subtype) := by
  let toFun : Representation.IntertwiningMap (Representation.ind A.subtype ρ) σ →
      Representation.IntertwiningMap ρ (σ.comp A.subtype) := fun F =>
    { toLinearMap := F.toLinearMap.comp (Representation.IndV.mk A.subtype ρ 1)
      isIntertwining' := fun a => by
        ext w
        simp only [LinearMap.comp_apply, MonoidHom.comp_apply, Subgroup.coe_subtype]
        have hrel : Representation.IndV.mk A.subtype ρ 1 (ρ a w) =
            Representation.ind A.subtype ρ (a : G) (Representation.IndV.mk A.subtype ρ 1 w) := by
          rw [Representation.ind_mk, one_mul]
          have hc := Representation.Coinvariants.mk_self_apply
            (Representation.tprod ((Representation.leftRegular ℂ G).comp A.subtype) ρ)
            a (MonoidAlgebra.single ((a : G)⁻¹) (1 : ℂ) ⊗ₜ[ℂ] w)
          have hlr : (Representation.leftRegular ℂ G (a : G))
              (MonoidAlgebra.single ((a : G)⁻¹) (1 : ℂ)) =
              MonoidAlgebra.single (1 : G) (1 : ℂ) := by
            simp [Representation.leftRegular]
          simpa [Representation.IndV.mk, hlr] using hc
        have hF := LinearMap.ext_iff.mp (F.isIntertwining' (a : G))
            (Representation.IndV.mk A.subtype ρ 1 w)
        simp only [LinearMap.comp_apply] at hF
        change F.toLinearMap (Representation.IndV.mk A.subtype ρ 1 (ρ a w)) =
          σ (a : G) (F.toLinearMap (Representation.IndV.mk A.subtype ρ 1 w))
        rw [hrel]
        exact hF }
  let coeffEquiv : MonoidAlgebra ℂ G ≃ₗ[ℂ] (G →₀ ℂ) := MonoidAlgebra.coeffLinearEquiv ℂ
  have hcoeff_single : ∀ g : G,
      coeffEquiv (MonoidAlgebra.single g (1 : ℂ)) = Finsupp.single g (1 : ℂ) := fun _ => rfl
  let invFun : Representation.IntertwiningMap ρ (σ.comp A.subtype) →
      Representation.IntertwiningMap (Representation.ind A.subtype ρ) σ := fun f =>
    let linFromG : MonoidAlgebra ℂ G →ₗ[ℂ] W →ₗ[ℂ] V :=
      (Finsupp.lsum ℂ fun g : G =>
        LinearMap.smulRight (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
          ((σ g⁻¹).comp f.toLinearMap)).comp coeffEquiv.toLinearMap
    let baseMap : TensorProduct ℂ (MonoidAlgebra ℂ G) W →ₗ[ℂ] V :=
      TensorProduct.lift linFromG
    have hbase_single : ∀ (g : G) (w : W),
        baseMap (MonoidAlgebra.single g (1 : ℂ) ⊗ₜ[ℂ] w) = σ g⁻¹ (f.toLinearMap w) := by
      intro g w
      simp [baseMap, linFromG, hcoeff_single]
    let liftMap : Representation.IndV A.subtype ρ →ₗ[ℂ] V :=
      Representation.Coinvariants.lift
        (Representation.tprod ((Representation.leftRegular ℂ G).comp A.subtype) ρ)
        baseMap fun a => by
          apply TensorProduct.ext
          apply MonoidAlgebra.lhom_ext'
          intro g
          apply LinearMap.ext_ring
          ext w
          have hlr : (Representation.leftRegular ℂ G (a : G))
              (MonoidAlgebra.single g (1 : ℂ)) =
              MonoidAlgebra.single ((a : G) * g) (1 : ℂ) := by
            simp [Representation.leftRegular]
          change baseMap (Representation.leftRegular ℂ G (a : G) (MonoidAlgebra.single g 1) ⊗ₜ[ℂ] ρ a w) =
            baseMap (MonoidAlgebra.single g 1 ⊗ₜ[ℂ] w)
          rw [hlr, hbase_single, hbase_single]
          have hf := LinearMap.ext_iff.mp (f.isIntertwining' a) w
          simp only [LinearMap.comp_apply, MonoidHom.comp_apply, Subgroup.coe_subtype] at hf
          rw [hf, mul_inv_rev, ← Module.End.mul_apply, ← map_mul, mul_assoc, inv_mul_cancel,
            mul_one]
    have hlift_mk : ∀ (g : G) (w : W),
        liftMap (Representation.IndV.mk A.subtype ρ g w) = σ g⁻¹ (f.toLinearMap w) := by
      intro g w
      change baseMap (MonoidAlgebra.single g (1 : ℂ) ⊗ₜ[ℂ] w) = σ g⁻¹ (f.toLinearMap w)
      exact hbase_single g w
    { toLinearMap := liftMap
      isIntertwining' := fun x => by
        refine Representation.IndV.hom_ext A.subtype ρ fun g => ?_
        ext w
        change liftMap (Representation.ind A.subtype ρ x (Representation.IndV.mk A.subtype ρ g w)) =
          σ x (liftMap (Representation.IndV.mk A.subtype ρ g w))
        rw [Representation.ind_mk, hlift_mk, hlift_mk, mul_inv_rev, inv_inv, map_mul,
          Module.End.mul_apply] }
  have hinv_mk : ∀ (f : Representation.IntertwiningMap ρ (σ.comp A.subtype)) (g : G) (w : W),
      (invFun f).toLinearMap (Representation.IndV.mk A.subtype ρ g w) = σ g⁻¹ (f.toLinearMap w) := by
    intro f g w
    change TensorProduct.lift
      ((Finsupp.lsum ℂ fun y : G =>
        LinearMap.smulRight (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
          ((σ y⁻¹).comp f.toLinearMap)).comp coeffEquiv.toLinearMap)
      (MonoidAlgebra.single g (1 : ℂ) ⊗ₜ[ℂ] w) = σ g⁻¹ (f.toLinearMap w)
    simp [hcoeff_single]
  exact
    { toFun := toFun
      map_add' := fun F₁ F₂ => by ext w; rfl
      map_smul' := fun c F => by ext w; rfl
      invFun := invFun
      left_inv := fun F => by
        ext1
        refine Representation.IndV.hom_ext A.subtype ρ fun g => ?_
        ext w
        change (invFun (toFun F)).toLinearMap (Representation.IndV.mk A.subtype ρ g w) =
          F.toLinearMap (Representation.IndV.mk A.subtype ρ g w)
        rw [hinv_mk]
        change σ g⁻¹ (F.toLinearMap (Representation.IndV.mk A.subtype ρ 1 w)) =
          F.toLinearMap (Representation.IndV.mk A.subtype ρ g w)
        have hF : F.toLinearMap
            (Representation.ind A.subtype ρ g⁻¹ (Representation.IndV.mk A.subtype ρ 1 w)) =
            σ g⁻¹ (F.toLinearMap (Representation.IndV.mk A.subtype ρ 1 w)) :=
          LinearMap.ext_iff.mp (F.isIntertwining' g⁻¹) (Representation.IndV.mk A.subtype ρ 1 w)
        rw [← hF, Representation.ind_mk, inv_inv, one_mul]
      right_inv := fun f => by
        ext w
        change (invFun f).toLinearMap (Representation.IndV.mk A.subtype ρ 1 w) = f.toLinearMap w
        rw [hinv_mk, inv_one, map_one, Module.End.one_apply] }

/-- Frobenius reciprocity on `homDim = Module.finrank ℂ (IntertwiningMap _ _)`. -/
theorem frobenius_reciprocity_homDim {G W V : Type*} [Group G] [Fintype G]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (A : Subgroup G) (ρ : Representation ℂ A W) (σ : Representation ℂ G V) :
    homDim (Representation.ind A.subtype ρ) σ = homDim ρ (σ.comp A.subtype) :=
  (frobeniusIntertwiningEquiv A ρ σ).finrank_eq

/-- Combined proof of `frobenius_reciprocity_finrank`. -/
theorem frobenius_reciprocity_finrank_proof :
    (∀ {G : Type} [Group G] [Fintype G] (A : Subgroup G) [Fintype A] [DecidablePred (· ∈ A)]
      (f : ClassFunc G) (ψ : A → ℂ),
      classInner (f : G → ℂ) (indChar A ψ) = classInner (fun a : A => (f : G → ℂ) a) ψ) ∧
    (∀ {G W V : Type} [Group G] [Fintype G]
      [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
      [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (A : Subgroup G) (ρ : Representation ℂ A W) (σ : Representation ℂ G V),
      homDim (Representation.ind A.subtype ρ) σ = homDim ρ (σ.comp A.subtype)) :=
  ⟨fun {_} _ _ A _ _ f ψ => frobenius_reciprocity_classInner A f ψ,
   fun {_ _ _} _ _ _ _ _ _ _ _ A ρ σ => frobenius_reciprocity_homDim A ρ σ⟩

/-! ### Finite Cyclic Group Characters & Orthogonality -/

/-- `n`-th root of unity `exp(2πi k / n)` as a unit in `ℂˣ`. -/
noncomputable def rootUnit (n : ℕ) (k : ℕ) : ℂˣ :=
  Units.mk0 (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ))) (Complex.exp_ne_zero _)

lemma rootUnit_pow_eq (n k m : ℕ) :
    ((rootUnit n k : ℂˣ) ^ m : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I * ((k * m : ℕ) : ℂ) / (n : ℂ)) := by
  simp only [rootUnit, Units.val_mk0, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma rootUnit_pow_n (n : ℕ) (hn : 0 < n) (k : ℕ) : (rootUnit n k) ^ n = 1 := by
  ext
  rw [Units.val_pow_eq_pow_val, rootUnit_pow_eq]
  have hn_ne : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have harg : 2 * ↑Real.pi * Complex.I * ↑(k * n) / ↑n = (k : ℕ) * (2 * ↑Real.pi * Complex.I) := by
    push_cast
    field_simp [hn_ne]
  rw [harg, Complex.exp_nat_mul_two_pi_mul_I]
  exact Units.val_one.symm

lemma rootUnit_eq_one_iff {n : ℕ} (hn : 0 < n) {k : ℕ} (hk : k < n) :
    (rootUnit n k : ℂ) = 1 ↔ k = 0 := by
  simp only [rootUnit, Units.val_mk0, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨m, hm⟩
    have hn_ne : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    have h2pi_ne : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hmul : (2 * ↑Real.pi * Complex.I) * ((k : ℂ) / (n : ℂ)) =
        (2 * ↑Real.pi * Complex.I) * (m : ℂ) := by
      calc (2 * ↑Real.pi * Complex.I) * ((k : ℂ) / (n : ℂ))
          = 2 * ↑Real.pi * Complex.I * (k : ℂ) / (n : ℂ) := by ring
        _ = (m : ℂ) * (2 * ↑Real.pi * Complex.I) := hm
        _ = (2 * ↑Real.pi * Complex.I) * (m : ℂ) := by ring
    have hkn : (k : ℂ) / (n : ℂ) = (m : ℂ) := mul_left_cancel₀ h2pi_ne hmul
    have hkm : (k : ℂ) = (m : ℂ) * (n : ℂ) := (div_eq_iff hn_ne).mp hkn
    have hkmR : (k : ℝ) = (m : ℝ) * (n : ℝ) := by
      have := congr_arg Complex.re hkm
      simpa using this
    have hkmZ : (k : ℤ) = m * (n : ℤ) := by exact_mod_cast hkmR
    have hlt : (k : ℤ) < (n : ℤ) := by exact_mod_cast hk
    have hge0 : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg k
    have hm0 : m = 0 := by nlinarith
    subst hm0
    omega
  · rintro rfl
    exact ⟨0, by simp⟩

/-- Character `Multiplicative (ZMod n) →* ℂˣ` sending `ofAdd x ↦ (rootUnit n k)^(x.val)`. -/
noncomputable def zmodChar (n : ℕ) [NeZero n] (k : Fin n) : Multiplicative (ZMod n) →* ℂˣ where
  toFun x := (rootUnit n k.val) ^ (Multiplicative.toAdd x).val
  map_one' := by simp
  map_mul' x y := by
    have hn : 0 < n := NeZero.pos n
    change (rootUnit n k.val) ^ ((Multiplicative.toAdd x + Multiplicative.toAdd y).val) =
      (rootUnit n k.val) ^ (Multiplicative.toAdd x).val *
      (rootUnit n k.val) ^ (Multiplicative.toAdd y).val
    rw [ZMod.val_add, ← pow_add]
    set s := (Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val
    have hdiv := Nat.div_add_mod s n
    have hpow := rootUnit_pow_n n hn k.val
    calc (rootUnit n k.val) ^ (s % n)
        = (rootUnit n k.val) ^ (n * (s / n)) * (rootUnit n k.val) ^ (s % n) := by
            rw [pow_mul, hpow, one_pow, one_mul]
      _ = (rootUnit n k.val) ^ (n * (s / n) + s % n) := by rw [← pow_add]
      _ = (rootUnit n k.val) ^ s := by rw [hdiv]

/-- Geometric sum of `n`-th roots of unity: `∑ k : Fin n, (rootUnit n k)^m = if n ∣ m then n else 0`. -/
lemma sum_rootUnit_pow (n : ℕ) (hn : 0 < n) (m : ℕ) :
    ∑ k : Fin n, ((rootUnit n k.val : ℂˣ) ^ m : ℂ) = if n ∣ m then (n : ℂ) else 0 := by
  have hterm : ∀ k : Fin n, ((rootUnit n k.val : ℂˣ) ^ m : ℂ) = ((rootUnit n (m % n) : ℂ)) ^ k.val := by
    intro k
    rw [rootUnit_pow_eq]
    simp only [rootUnit, Units.val_mk0, ← Complex.exp_nat_mul]
    have hdiv := Nat.div_add_mod m n
    have hn_ne : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    have harg : 2 * ↑Real.pi * Complex.I * ↑(k.val * m) / ↑n =
        ↑k.val * (2 * ↑Real.pi * Complex.I * ↑(m % n) / ↑n) +
        (k.val * (m / n) : ℕ) * (2 * ↑Real.pi * Complex.I) := by
      have hm_eq : (m : ℂ) = (n : ℂ) * ((m / n : ℕ) : ℂ) + ((m % n : ℕ) : ℂ) := by
        exact_mod_cast hdiv.symm
      push_cast
      rw [hm_eq]
      field_simp [hn_ne]
      ring
    rw [harg, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  simp_rw [hterm]
  split_ifs with hdiv
  · have hmod : m % n = 0 := Nat.mod_eq_zero_of_dvd hdiv
    simp [hmod, rootUnit]
  · have hmod_ne : m % n ≠ 0 := fun h => hdiv (Nat.dvd_of_mod_eq_zero h)
    have hmod_lt : m % n < n := Nat.mod_lt m hn
    set w : ℂ := (rootUnit n (m % n) : ℂ)
    have hw_ne : w ≠ 1 := by
      intro h
      exact hmod_ne ((rootUnit_eq_one_iff hn hmod_lt).mp h)
    have hw_pow : w ^ n = 1 := by
      have := congr_arg Units.val (rootUnit_pow_n n hn (m % n))
      simpa [w] using this
    have hgeom : (∑ k : Fin n, w ^ k.val) * (w - 1) = 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun k => w ^ k) n]
      rw [geom_sum_mul, hw_pow, sub_self]
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hw_ne)

/-- Every finite cyclic group `H` is multiplicatively isomorphic to `Multiplicative (ZMod |H|)`. -/
noncomputable def cyclicMulEquivZMod (H : Type*) [Group H] [Fintype H] [IsCyclic H] :
    H ≃* Multiplicative (ZMod (Fintype.card H)) := by
  classical
  set n := Fintype.card H
  have hn : 0 < n := Fintype.card_pos_iff.mpr ⟨1⟩
  have : NeZero n := ⟨hn.ne'⟩
  let a : H := Classical.choose (IsCyclic.exists_generator (α := H))
  have ha : ∀ x : H, x ∈ Subgroup.zpowers a :=
    Classical.choose_spec (IsCyclic.exists_generator (α := H))
  have ha_pow : a ^ n = 1 := pow_card_eq_one
  let f : Multiplicative (ZMod n) →* H :=
    { toFun := fun x => a ^ (Multiplicative.toAdd x).val
      map_one' := by simp
      map_mul' := fun x y => by
        change a ^ ((Multiplicative.toAdd x + Multiplicative.toAdd y).val) =
          a ^ (Multiplicative.toAdd x).val * a ^ (Multiplicative.toAdd y).val
        rw [ZMod.val_add, ← pow_add]
        set s := (Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val
        have hdiv := Nat.div_add_mod s n
        calc a ^ (s % n)
            = a ^ (n * (s / n)) * a ^ (s % n) := by rw [pow_mul, ha_pow, one_pow, one_mul]
          _ = a ^ (n * (s / n) + s % n) := by rw [← pow_add]
          _ = a ^ s := by rw [hdiv] }
  have hsurj : Function.Surjective f := by
    intro y
    obtain ⟨m, rfl⟩ := ha y
    refine ⟨Multiplicative.ofAdd (m : ZMod n), ?_⟩
    change a ^ ((m : ZMod n).val) = a ^ m
    have hmod : (m : ℤ) % (n : ℤ) = ((m : ZMod n).val : ℤ) := by
      have hdiv_iff : (n : ℤ) ∣ (((m : ZMod n).val : ℤ) - m) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simp
      have hlt : (m : ZMod n).val < n := ZMod.val_lt _
      rcases hdiv_iff with ⟨q, hq⟩
      have hm_eq : m = ((m : ZMod n).val : ℤ) + (n : ℤ) * (-q) := by linarith
      conv_lhs => rw [hm_eq]
      rw [Int.add_mul_emod_self_left,
        Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt)]
    have hdiv : (n : ℤ) * (m / (n : ℤ)) + m % (n : ℤ) = m := Int.mul_ediv_add_emod m (n : ℤ)
    have hzn : a ^ (n : ℤ) = 1 := by exact_mod_cast ha_pow
    calc a ^ ((m : ZMod n).val)
        = a ^ (((m : ZMod n).val : ℤ)) := (zpow_natCast a _).symm
      _ = a ^ ((n : ℤ) * (m / (n : ℤ))) * a ^ (m % (n : ℤ)) := by
            rw [zpow_mul, hzn, one_zpow, one_mul, hmod]
      _ = a ^ ((n : ℤ) * (m / (n : ℤ)) + m % (n : ℤ)) := by rw [← zpow_add]
      _ = a ^ m := by rw [hdiv]
  have hcard : Fintype.card (Multiplicative (ZMod n)) = Fintype.card H := by
    simp [n, ZMod.card]
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_surjective_and_card f).mpr ⟨hsurj, hcard⟩
  exact (MulEquiv.ofBijective f hbij).symm

/-- Bijection `Fin n ≃ (Multiplicative (ZMod n) →* ℂˣ)` via `zmodChar n`. -/
lemma zmodChar_bijective (n : ℕ) [NeZero n] : Function.Bijective (zmodChar n) := by
  classical
  have hn : 0 < n := NeZero.pos n
  let g₁ : Multiplicative (ZMod n) := Multiplicative.ofAdd (1 : ZMod n)
  have hinj : Function.Injective (zmodChar n) := by
    intro k₁ k₂ hEq
    by_cases hn1 : n = 1
    · exact Fin.ext (by omega)
    · have h1 := congr_arg (fun φ : Multiplicative (ZMod n) →* ℂˣ => (φ g₁ : ℂ)) hEq
      have h1val : (1 : ZMod n).val = 1 :=
        (ZMod.val_one_eq_one_mod n).trans (Nat.mod_eq_of_lt (by omega))
      simp only [zmodChar, MonoidHom.coe_mk, OneHom.coe_mk, g₁, toAdd_ofAdd, h1val,
        pow_one] at h1
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · have hdiff : (rootUnit n (k₂.val - k₁.val) : ℂ) = 1 := by
          have hprod : (rootUnit n k₁.val : ℂ) * (rootUnit n (k₂.val - k₁.val) : ℂ) =
              (rootUnit n k₂.val : ℂ) := by
            simp only [rootUnit, Units.val_mk0, ← Complex.exp_add]
            congr 1
            have : ((k₂.val - k₁.val : ℕ) : ℂ) = (k₂.val : ℂ) - (k₁.val : ℂ) := Nat.cast_sub hlt.le
            rw [this]; ring
          rw [h1] at hprod
          exact mul_left_cancel₀ (Units.ne_zero _) (hprod.trans (mul_one _).symm)
        have := (rootUnit_eq_one_iff hn (by omega : k₂.val - k₁.val < n)).mp hdiff
        omega
      · have hdiff : (rootUnit n (k₁.val - k₂.val) : ℂ) = 1 := by
          have hprod : (rootUnit n k₂.val : ℂ) * (rootUnit n (k₁.val - k₂.val) : ℂ) =
              (rootUnit n k₁.val : ℂ) := by
            simp only [rootUnit, Units.val_mk0, ← Complex.exp_add]
            congr 1
            have : ((k₁.val - k₂.val : ℕ) : ℂ) = (k₁.val : ℂ) - (k₂.val : ℂ) := Nat.cast_sub hlt.le
            rw [this]; ring
          rw [← h1] at hprod
          exact mul_left_cancel₀ (Units.ne_zero _) (hprod.trans (mul_one _).symm)
        have := (rootUnit_eq_one_iff hn (by omega : k₁.val - k₂.val < n)).mp hdiff
        omega
  have hcard_le : Fintype.card (Multiplicative (ZMod n) →* ℂˣ) ≤ n := by
    let eval1 : (Multiplicative (ZMod n) →* ℂˣ) → ℂ := fun χ => (χ g₁ : ℂ)
    have heval_inj : Function.Injective eval1 := by
      intro χ₁ χ₂ hEq
      have hu : χ₁ g₁ = χ₂ g₁ := Units.ext hEq
      refine MonoidHom.ext fun x => ?_
      have hx : x = g₁ ^ (Multiplicative.toAdd x).val := by
        apply Multiplicative.toAdd.injective
        simp only [g₁, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
      rw [hx, map_pow, map_pow, hu]
    have hpoly_ne : (Polynomial.X ^ n - Polynomial.C (1 : ℂ) : Polynomial ℂ) ≠ 0 := by
      intro h0
      have hdeg := congr_arg Polynomial.natDegree h0
      rw [Polynomial.natDegree_X_pow_sub_C, Polynomial.natDegree_zero] at hdeg
      omega
    have hmem : ∀ χ : Multiplicative (ZMod n) →* ℂˣ,
        eval1 χ ∈ (Polynomial.X ^ n - Polynomial.C (1 : ℂ) : Polynomial ℂ).roots.toFinset := by
      intro χ
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hpoly_ne]
      simp only [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C, eval1]
      have hg_pow : g₁ ^ n = 1 := by
        apply Multiplicative.toAdd.injective
        simp only [g₁, toAdd_pow, toAdd_ofAdd, toAdd_one, nsmul_eq_mul, mul_one,
          ZMod.natCast_self]
      have hpow : ((χ g₁ : ℂˣ) ^ n : ℂ) = 1 := by
        rw [← Units.val_pow_eq_pow_val, ← map_pow, hg_pow, map_one, Units.val_one]
      exact sub_eq_zero.mpr hpow
    calc Fintype.card (Multiplicative (ZMod n) →* ℂˣ)
        = (Finset.univ.image eval1).card := (Finset.card_image_of_injective _ heval_inj).symm
      _ ≤ (Polynomial.X ^ n - Polynomial.C (1 : ℂ) : Polynomial ℂ).roots.toFinset.card :=
          Finset.card_le_card fun z hz => by
            rcases Finset.mem_image.mp hz with ⟨χ, _, rfl⟩
            exact hmem χ
      _ ≤ (Polynomial.X ^ n - Polynomial.C (1 : ℂ) : Polynomial ℂ).roots.card :=
          Multiset.toFinset_card_le _
      _ ≤ (Polynomial.X ^ n - Polynomial.C (1 : ℂ) : Polynomial ℂ).natDegree :=
          Polynomial.card_roots' _
      _ = n := Polynomial.natDegree_X_pow_sub_C
  have hge : Fintype.card (Fin n) ≤ Fintype.card (Multiplicative (ZMod n) →* ℂˣ) :=
    Fintype.card_le_of_injective _ hinj
  exact (Fintype.bijective_iff_injective_and_card (zmodChar n)).mpr
    ⟨hinj, le_antisymm hge (by simpa using hcard_le)⟩

/-- Finite cyclic group character sum: `∑ χ : H →* ℂˣ, (χ h : ℂ) = if h = 1 then |H| else 0`. -/
theorem sum_cyclic_chars {H : Type*} [Group H] [Fintype H] [DecidableEq H] [IsCyclic H] (h : H) :
    ∑ χ : H →* ℂˣ, (χ h : ℂ) = if h = 1 then (Fintype.card H : ℂ) else 0 := by
  set n := Fintype.card H
  have hn : 0 < n := Fintype.card_pos_iff.mpr ⟨1⟩
  have : NeZero n := ⟨hn.ne'⟩
  let e := cyclicMulEquivZMod H
  let toChar : Fin n ≃ (H →* ℂˣ) :=
    (Equiv.ofBijective (zmodChar n) (zmodChar_bijective n)).trans
      { toFun := fun ψ => ψ.comp e.toMonoidHom
        invFun := fun χ => χ.comp e.symm.toMonoidHom
        left_inv := fun ψ => by ext x; simp
        right_inv := fun χ => by ext x; simp }
  rw [← Fintype.sum_equiv toChar (fun k => (toChar k h : ℂ)) (fun χ => (χ h : ℂ)) (fun _ => rfl)]
  change ∑ k : Fin n, ((rootUnit n k.val : ℂˣ) ^ (Multiplicative.toAdd (e h)).val : ℂ) =
    if h = 1 then (n : ℂ) else 0
  rw [sum_rootUnit_pow n hn (Multiplicative.toAdd (e h)).val]
  have hiff : n ∣ (Multiplicative.toAdd (e h)).val ↔ h = 1 := by
    have hlt : (Multiplicative.toAdd (e h)).val < n := ZMod.val_lt _
    constructor
    · intro hdvd
      have h0 : (Multiplicative.toAdd (e h)).val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
      have he1 : e h = 1 := by
        apply Multiplicative.toAdd.injective
        rw [toAdd_one]
        exact (ZMod.val_eq_zero _).mp h0
      exact e.injective (he1.trans (map_one e).symm)
    · rintro rfl
      simp
  simp [hiff]

/-- Every character `χ : H →* ℂˣ` on a finite group has unit-modulus values (`star (χ h) = χ h⁻¹`). -/
lemma char_star_eq_inv {H : Type*} [Group H] [Fintype H] (χ : H →* ℂˣ) (h : H) :
    star (χ h : ℂ) = (χ h⁻¹ : ℂ) := by
  have hpos : 0 < Fintype.card H := Fintype.card_pos_iff.mpr ⟨1⟩
  have hpow : ((χ h : ℂ)) ^ Fintype.card H = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one, map_one, Units.val_one]
  have hnorm_pow : ‖(χ h : ℂ)‖ ^ Fintype.card H = (1 : ℝ) ^ Fintype.card H := by
    rw [← norm_pow, hpow, norm_one, one_pow]
  have hnorm1 : ‖(χ h : ℂ)‖ = 1 :=
    (pow_left_inj₀ (norm_nonneg _) zero_le_one hpos.ne').mp hnorm_pow
  have hmul : star (χ h : ℂ) * (χ h : ℂ) = 1 := by
    change starRingEnd ℂ (χ h : ℂ) * (χ h : ℂ) = 1
    rw [Complex.conj_mul', hnorm1]
    norm_num
  have hinv : (χ h⁻¹ : ℂ) * (χ h : ℂ) = 1 := by
    rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]
  exact mul_right_cancel₀ (Units.ne_zero (χ h)) (hmul.trans hinv.symm)

/-- Cyclic Fourier inversion / orthogonality: a function on a finite cyclic group orthogonal to
every character `χ : H →* ℂˣ` is identically zero. -/
theorem cyclic_fourier_eq_zero {H : Type*} [Group H] [Fintype H] [IsCyclic H]
    (g : H → ℂ) (horth : ∀ χ : H →* ℂˣ, classInner g (fun h => (χ h : ℂ)) = 0) :
    g = 0 := by
  classical
  ext y
  have hHne : (Fintype.card H : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := H)
  have hsum0 : ∀ χ : H →* ℂˣ, ∑ x : H, star (g x) * (χ x : ℂ) = 0 := fun χ => by
    have h0 := horth χ
    unfold classInner at h0
    exact (mul_eq_zero.mp h0).resolve_left (inv_ne_zero hHne)
  have hcalc : (0 : ℂ) = (Fintype.card H : ℂ) * star (g y) := by
    calc (0 : ℂ)
        = ∑ χ : H →* ℂˣ, star (χ y : ℂ) * (∑ x : H, star (g x) * (χ x : ℂ)) := by
            simp_rw [hsum0, mul_zero, Finset.sum_const_zero]
      _ = ∑ x : H, star (g x) * (∑ χ : H →* ℂˣ, (χ (y⁻¹ * x) : ℂ)) := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => ?_
            refine Finset.sum_congr rfl fun χ _ => ?_
            rw [char_star_eq_inv, map_mul, Units.val_mul]
            ring
      _ = ∑ x : H, star (g x) * (if y⁻¹ * x = 1 then (Fintype.card H : ℂ) else 0) := by
            simp_rw [sum_cyclic_chars]
      _ = (Fintype.card H : ℂ) * star (g y) := by
            rw [Finset.sum_eq_single y]
            · simp [mul_comm]
            · intro x _ hxy
              have : y⁻¹ * x ≠ 1 := fun h => hxy (inv_mul_eq_one.mp h).symm
              simp [this]
            · intro hy; exact absurd (Finset.mem_univ y) hy
  have hsy : star (g y) = 0 := (mul_eq_zero.mp hcalc.symm).resolve_left hHne
  simpa using congr_arg star hsy

/-! ### Riesz Representation on `ClassFunc G` & Cyclic-Induced Span Theorem -/

/-- Indicator class function of the conjugacy class of `x : G`. -/
def classIndicator {G : Type*} [Group G] [Fintype G] [DecidableEq G] (x : G) : ClassFunc G :=
  ⟨fun g => if ∃ h : G, h * x * h⁻¹ = g then 1 else 0, by
    intro g k
    have hiff : (∃ h : G, h * x * h⁻¹ = k * g * k⁻¹) ↔ (∃ h : G, h * x * h⁻¹ = g) := by
      constructor
      · rintro ⟨h, hh⟩
        exact ⟨k⁻¹ * h, by
          calc (k⁻¹ * h) * x * (k⁻¹ * h)⁻¹
              = k⁻¹ * (h * x * h⁻¹) * k := by group
            _ = k⁻¹ * (k * g * k⁻¹) * k := by rw [hh]
            _ = g := by group⟩
      · rintro ⟨h, hh⟩
        exact ⟨k * h, by
          calc (k * h) * x * (k * h)⁻¹
              = k * (h * x * h⁻¹) * k⁻¹ := by group
            _ = k * g * k⁻¹ := by rw [hh]⟩
    simp [hiff]⟩

/-- Size of the conjugacy class of `x : G`. -/
def classSize {G : Type*} [Group G] [Fintype G] [DecidableEq G] (x : G) : ℕ :=
  (Finset.univ.filter fun g : G => ∃ h : G, h * x * h⁻¹ = g).card

lemma classSize_pos {G : Type*} [Group G] [Fintype G] [DecidableEq G] (x : G) :
    0 < classSize x := by
  refine Finset.card_pos.mpr ⟨x, ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨1, by group⟩

lemma classSize_conj {G : Type*} [Group G] [Fintype G] [DecidableEq G] (x k : G) :
    classSize (k * x * k⁻¹) = classSize x := by
  unfold classSize
  congr 1
  ext g
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h, hh⟩
    exact ⟨h * k, by rw [← hh]; group⟩
  · rintro ⟨h, hh⟩
    exact ⟨h * k⁻¹, by rw [← hh]; group⟩

lemma classFunc_expand_indicators {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (h : ClassFunc G) :
    h = ∑ x : G, (((classSize x : ℂ))⁻¹ * (h : G → ℂ) x) • classIndicator x := by
  ext g
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, classIndicator]
  have hterm : ∀ x : G, ((classSize x : ℂ)⁻¹ * (h : G → ℂ) x) *
      (if ∃ k : G, k * x * k⁻¹ = g then (1 : ℂ) else 0) =
      if ∃ k : G, k * g * k⁻¹ = x then ((classSize g : ℂ)⁻¹ * (h : G → ℂ) g) else 0 := by
    intro x
    have hiff : (∃ k : G, k * x * k⁻¹ = g) ↔ (∃ k : G, k * g * k⁻¹ = x) := by
      constructor
      · rintro ⟨k, rfl⟩; exact ⟨k⁻¹, by group⟩
      · rintro ⟨k, rfl⟩; exact ⟨k⁻¹, by group⟩
    by_cases hex : ∃ k : G, k * g * k⁻¹ = x
    · rcases hex with ⟨k, rfl⟩
      have hex' : ∃ k' : G, k' * (k * g * k⁻¹) * k'⁻¹ = g := ⟨k⁻¹, by group⟩
      have hex2 : ∃ k' : G, k' * g * k'⁻¹ = k * g * k⁻¹ := ⟨k, rfl⟩
      simp only [hex', ↓reduceIte, hex2, classSize_conj, h.2 g k, mul_one]
    · have hex' : ¬ ∃ k : G, k * x * k⁻¹ = g := fun hx => hex (hiff.mp hx)
      simp only [hex', ↓reduceIte, hex, mul_zero]
  simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  symm
  change (classSize g : ℂ) * ((classSize g : ℂ)⁻¹ * (h : G → ℂ) g) = (h : G → ℂ) g
  have hne : (classSize g : ℂ) ≠ 0 := by exact_mod_cast (classSize_pos g).ne'
  field_simp [hne]

/-- Riesz representation on `ClassFunc G`: every `ℂ`-linear functional `Δ : ClassFunc G →ₗ[ℂ] ℂ`
is represented by `classInner u ·` for an explicit `u : ClassFunc G`. -/
theorem classFunc_riesz {G : Type*} [Group G] [Fintype G] (Δ : ClassFunc G →ₗ[ℂ] ℂ) :
    ∃ u : ClassFunc G, ∀ h : ClassFunc G, Δ h = classInner (u : G → ℂ) (h : G → ℂ) := by
  classical
  let uFun : G → ℂ := fun x =>
    (Fintype.card G : ℂ) * star (((classSize x : ℂ))⁻¹ * Δ (classIndicator x))
  have hu_conj : ∀ x k : G, uFun (k * x * k⁻¹) = uFun x := by
    intro x k
    simp only [uFun, classSize_conj]
    have hind : classIndicator (k * x * k⁻¹) = classIndicator x := by
      ext g
      simp only [classIndicator, Submodule.coe_mk]
      have hiff : (∃ h : G, h * (k * x * k⁻¹) * h⁻¹ = g) ↔ (∃ h : G, h * x * h⁻¹ = g) := by
        constructor
        · rintro ⟨h, hh⟩; exact ⟨h * k, by rw [← hh]; group⟩
        · rintro ⟨h, hh⟩; exact ⟨h * k⁻¹, by rw [← hh]; group⟩
      simp [hiff]
    rw [hind]
  refine ⟨⟨uFun, hu_conj⟩, fun h => ?_⟩
  have hexp := classFunc_expand_indicators h
  have hGne : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := G)
  calc Δ h
      = Δ (∑ x : G, (((classSize x : ℂ))⁻¹ * (h : G → ℂ) x) • classIndicator x) := by
          conv_lhs => rw [hexp]
    _ = ∑ x : G, ((classSize x : ℂ))⁻¹ * (h : G → ℂ) x * Δ (classIndicator x) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun x _ => by rw [map_smul, smul_eq_mul]
    _ = (Fintype.card G : ℂ)⁻¹ * ∑ x : G, star (uFun x) * (h : G → ℂ) x := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          simp only [uFun, star_mul', star_star]
          have hGstar : star (Fintype.card G : ℂ) = (Fintype.card G : ℂ) := by simp
          rw [hGstar]
          field_simp [hGne]

/-- **Main Section 5 Theorem (`cyclic_induced_spans_class_functions`):**
(1) Orthogonality to all cyclic-induced characters implies zero;
(2) `cyclicInducedSpan G = ⊤`;
(3) Any `ℂ`-linear functional vanishing on all cyclic-induced characters is zero. -/
theorem cyclic_induced_spans_class_functions_proof (G : Type*) [Group G] [Fintype G] :
    (∀ f : ClassFunc G,
      (∀ (H : Subgroup G) [Fintype H] [IsCyclic H] [DecidablePred (· ∈ H)] (χ : H →* ℂˣ),
        classInner (f : G → ℂ) (indChar H (fun h => (χ h : ℂ))) = 0) →
      f = 0) ∧
    cyclicInducedSpan G = ⊤ ∧
    (∀ Δ : ClassFunc G →ₗ[ℂ] ℂ,
      (∀ (H : Subgroup G) [Fintype H] [IsCyclic H] [DecidablePred (· ∈ H)] (χ : H →* ℂˣ),
        Δ (indCharClassFunc H (fun h => (χ h : ℂ))) = 0) →
      Δ = 0) := by
  have hpart1 : ∀ f : ClassFunc G,
      (∀ (H : Subgroup G) [Fintype H] [IsCyclic H] [DecidablePred (· ∈ H)] (χ : H →* ℂˣ),
        classInner (f : G → ℂ) (indChar H (fun h => (χ h : ℂ))) = 0) →
      f = 0 := by
    intro f horth
    ext g
    classical
    let H : Subgroup G := Subgroup.zpowers g
    have hzero : (fun a : H => (f : G → ℂ) a) = 0 := by
      refine cyclic_fourier_eq_zero _ fun χ => ?_
      rw [← frobenius_reciprocity_classInner H f (fun h => (χ h : ℂ))]
      exact horth H χ
    have hg : (fun a : H => (f : G → ℂ) a) ⟨g, Subgroup.mem_zpowers g⟩ = 0 :=
      congr_fun hzero ⟨g, Subgroup.mem_zpowers g⟩
    simpa using hg
  have hpart3 : ∀ Δ : ClassFunc G →ₗ[ℂ] ℂ,
      (∀ (H : Subgroup G) [Fintype H] [IsCyclic H] [DecidablePred (· ∈ H)] (χ : H →* ℂˣ),
        Δ (indCharClassFunc H (fun h => (χ h : ℂ))) = 0) →
      Δ = 0 := by
    intro Δ hvan
    obtain ⟨u, hu⟩ := classFunc_riesz Δ
    have hu0 : u = 0 := hpart1 u fun H _ _ _ χ => by
      change classInner (u : G → ℂ) (indCharClassFunc H (fun h => (χ h : ℂ)) : G → ℂ) = 0
      rw [← hu]
      exact hvan H χ
    ext f
    rw [hu f, hu0]
    simp [classInner]
  have hpart2 : cyclicInducedSpan G = ⊤ := by
    classical
    by_contra hne
    let Q := ClassFunc G ⧸ cyclicInducedSpan G
    have hQ_nontriv : Nontrivial Q := Submodule.Quotient.nontrivial_iff.mpr hne
    obtain ⟨x₀, hx₀⟩ := exists_ne (0 : Q)
    let b := Module.finBasis ℂ Q
    have hex : ∃ i, b.repr x₀ i ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hx₀
      exact b.repr.injective (by ext i; simp [hall i])
    obtain ⟨i₀, hi₀⟩ := hex
    let φ : Q →ₗ[ℂ] ℂ := (b.repr x₀ i₀)⁻¹ • b.coord i₀
    have hφx₀ : φ x₀ = 1 := by
      simp [φ, Module.Basis.coord_apply, inv_mul_cancel₀ hi₀]
    let Δ : ClassFunc G →ₗ[ℂ] ℂ := φ.comp (Submodule.mkQ (cyclicInducedSpan G))
    have hΔ0 : Δ = 0 := hpart3 Δ fun H _ _ _ χ => by
      have hmem : indCharClassFunc H (fun h => (χ h : ℂ)) ∈ cyclicInducedSpan G := by
        refine Submodule.subset_span ?_
        refine ⟨H, inferInstance, χ, ?_⟩
        ext g
        simp only [indCharClassFunc, Submodule.coe_mk, indChar]
        congr 1
        exact congr_arg (fun inst => ((@Fintype.card H inst : ℂ))⁻¹) (Subsingleton.elim _ _)
      change φ (Submodule.Quotient.mk (indCharClassFunc H (fun h => (χ h : ℂ)))) = 0
      rw [(Submodule.Quotient.mk_eq_zero _).mpr hmem, map_zero]
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x₀
    have h0 : Δ y = 0 := by rw [hΔ0]; rfl
    have h1 : Δ y = 1 := hφx₀
    exact zero_ne_one (h0.symm.trans h1)
  exact ⟨hpart1, hpart2, hpart3⟩

/-! ### Section 5: Cyclic Squeeze & `C_5` Separation Insufficiency Test -/

theorem cyclic_squeeze_eq_proof {ι : Type*} [Fintype ι] (m r : ι → ℕ)
    (hle : ∀ i : ι, r i ≤ m i) (hsum : ∑ i : ι, m i ≤ ∑ i : ι, r i) :
    ∀ i : ι, m i = r i := by
  have heq : ∑ i : ι, r i = ∑ i : ι, m i :=
    le_antisymm (Finset.sum_le_sum fun i _ => hle i) hsum
  intro i
  exact ((Finset.sum_eq_sum_iff_of_le fun j _ => hle j).mp heq i (Finset.mem_univ i)).symm

theorem c5_reflection_and_total_insufficient_proof :
    ∃ m r : (Multiplicative (ZMod 5) →* ℂˣ) → ℕ,
      m 1 = r 1 ∧
      (∀ χ, m (conjChar χ) = m χ) ∧
      (∀ χ, r (conjChar χ) = r χ) ∧
      (∑ χ, m χ = ∑ χ, r χ) ∧
      (∀ χ, χ ≠ 1 → m χ = 1) ∧
      (∃ χ, χ ≠ 1 ∧ r χ = 0) ∧
      (∃ χ, χ ≠ 1 ∧ r χ = 2) ∧
      m ≠ r := by
  classical
  let g₁ : Multiplicative (ZMod 5) := Multiplicative.ofAdd (1 : ZMod 5)
  let m : (Multiplicative (ZMod 5) →* ℂˣ) → ℕ := fun χ => if χ = 1 then 0 else 1
  let r : (Multiplicative (ZMod 5) →* ℂˣ) → ℕ :=
    fun χ => if χ = 1 then 0 else if 0 < (χ g₁ : ℂ).re then 2 else 0
  have hbij : Function.Bijective (zmodChar 5) := zmodChar_bijective 5
  have h1val5 : (1 : ZMod 5).val = 1 := rfl
  have hre_k : ∀ k : Fin 5, ((zmodChar 5 k g₁ : ℂˣ) : ℂ).re = Real.cos (2 * Real.pi * k.val / 5) := by
    intro k
    have hval : ((zmodChar 5 k g₁ : ℂˣ) : ℂ) =
        Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) / (5 : ℂ)) := by
      simp [zmodChar, g₁, h1val5, rootUnit]
    rw [hval]
    have harg : (2 * ↑Real.pi * Complex.I * (k.val : ℂ) / (5 : ℂ)) =
        ((2 * Real.pi * k.val / 5 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_ofReal_mul_I_re]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcos1 : 0 < Real.cos (2 * Real.pi * (1 : ℕ) / 5) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> linarith
  have hcos4 : 0 < Real.cos (2 * Real.pi * (4 : ℕ) / 5) := by
    have : Real.cos (2 * Real.pi * (4 : ℕ) / 5) = Real.cos (2 * Real.pi * (1 : ℕ) / 5) := by
      have h1 : 2 * Real.pi * (4 : ℕ) / 5 = -(2 * Real.pi * (1 : ℕ) / 5) + 2 * Real.pi := by
        push_cast; ring
      rw [h1, Real.cos_add_two_pi, Real.cos_neg]
    rw [this]; exact hcos1
  have hcos2 : Real.cos (2 * Real.pi * (2 : ℕ) / 5) < 0 := by
    apply Real.cos_neg_of_pi_div_two_lt_of_lt <;> linarith
  have hcos3 : Real.cos (2 * Real.pi * (3 : ℕ) / 5) < 0 := by
    apply Real.cos_neg_of_pi_div_two_lt_of_lt <;> linarith
  have hz0 : zmodChar 5 0 = 1 := by
    ext x; simp [zmodChar, rootUnit]
  have hz_ne : ∀ k : Fin 5, k ≠ 0 → zmodChar 5 k ≠ 1 := fun k hk h1 =>
    hk (hbij.1 (h1.trans hz0.symm))
  have hinv_eq_one : ∀ χ : Multiplicative (ZMod 5) →* ℂˣ, conjChar χ = 1 ↔ χ = 1 := by
    intro χ
    constructor
    · intro h
      refine MonoidHom.ext fun x => ?_
      have hx := congr_arg (fun φ : Multiplicative (ZMod 5) →* ℂˣ => φ x) h
      simpa [conjChar] using hx
    · rintro rfl
      refine MonoidHom.ext fun x => by simp [conjChar]
  refine ⟨m, r, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [m, r]
  · intro χ; simp [m, hinv_eq_one]
  · intro χ
    have hre_conj : ((conjChar χ g₁ : ℂˣ) : ℂ).re = (χ g₁ : ℂ).re := by
      have h1 : ((conjChar χ g₁ : ℂˣ) : ℂ) = star (χ g₁ : ℂ) := by
        have h2 : (conjChar χ g₁ : ℂˣ) = χ g₁⁻¹ := by
          simp [conjChar]
        rw [h2, ← char_star_eq_inv]
      rw [h1]; simp
    simp [r, hinv_eq_one, hre_conj]
  · rw [← Fintype.sum_equiv (Equiv.ofBijective (zmodChar 5) hbij)
        (fun k => m (zmodChar 5 k)) (fun χ => m χ) (fun _ => rfl)]
    rw [← Fintype.sum_equiv (Equiv.ofBijective (zmodChar 5) hbij)
        (fun k => r (zmodChar 5 k)) (fun χ => r χ) (fun _ => rfl)]
    rw [Fin.sum_univ_five, Fin.sum_univ_five]
    have hm0 : m (zmodChar 5 0) = 0 := by simp [m, hz0]
    have hm1 : m (zmodChar 5 1) = 1 := by simp [m, hz_ne 1 (by decide)]
    have hm2 : m (zmodChar 5 2) = 1 := by simp [m, hz_ne 2 (by decide)]
    have hm3 : m (zmodChar 5 3) = 1 := by simp [m, hz_ne 3 (by decide)]
    have hm4 : m (zmodChar 5 4) = 1 := by simp [m, hz_ne 4 (by decide)]
    have hr0 : r (zmodChar 5 0) = 0 := by simp [r, hz0]
    have hr1 : r (zmodChar 5 1) = 2 := by
      simp only [r, hz_ne 1 (by decide), ↓reduceIte, hre_k 1, Fin.val_one, hcos1]
    have hr2 : r (zmodChar 5 2) = 0 := by
      simp only [r, hz_ne 2 (by decide), ↓reduceIte, hre_k 2, Fin.val_two, not_lt.mpr hcos2.le]
    have hr3 : r (zmodChar 5 3) = 0 := by
      have h3 : (3 : Fin 5).val = 3 := rfl
      simp only [r, hz_ne 3 (by decide), ↓reduceIte, hre_k 3, h3, not_lt.mpr hcos3.le]
    have hr4 : r (zmodChar 5 4) = 2 := by
      have h4 : (4 : Fin 5).val = 4 := rfl
      simp only [r, hz_ne 4 (by decide), ↓reduceIte, hre_k 4, h4, hcos4]
    omega
  · intro χ hχ; simp [m, hχ]
  · refine ⟨zmodChar 5 2, hz_ne 2 (by decide), ?_⟩
    simp only [r, hz_ne 2 (by decide), ↓reduceIte, hre_k 2, Fin.val_two, not_lt.mpr hcos2.le]
  · refine ⟨zmodChar 5 1, hz_ne 1 (by decide), ?_⟩
    simp only [r, hz_ne 1 (by decide), ↓reduceIte, hre_k 1, Fin.val_one, hcos1]
  · intro hEq
    have h1 := congr_fun hEq (zmodChar 5 1)
    have hm1 : m (zmodChar 5 1) = 1 := by simp [m, hz_ne 1 (by decide)]
    have hr1 : r (zmodChar 5 1) = 2 := by
      simp only [r, hz_ne 1 (by decide), ↓reduceIte, hre_k 1, Fin.val_one, hcos1]
    omega

end BSDRankCM
