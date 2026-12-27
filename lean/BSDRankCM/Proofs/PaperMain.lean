-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BSDRankCM.Defs.CyclicSpan
public import BSDRankCM.Defs.AnalyticEngine
public import BSDRankCM.Defs.DirectionAlgebra
public import BSDRankCM.Defs.DescentRelations
public import BSDRankCM.Defs.ArithmeticObjects
public import BSDRankCM.Defs.ExternalInputs
public import BSDRankCM.Proofs.CyclicSpan
public import BSDRankCM.Proofs.AnalyticEngine
public import BSDRankCM.Proofs.DirectionAlgebra
public import BSDRankCM.Proofs.DescentRelations
public import BSDRankCM.Proofs.Witnesses
public import Mathlib.RepresentationTheory.Maschke
public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.RepresentationTheory.Character
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.TensorProduct.Matrix

@[expose] public section

namespace BSDRankCM

open scoped BigOperators TensorProduct

/-! ### Part 1: Character of Induced Representations (`(ind A.subtype ρ).character = indChar A ρ.character`) -/

/-- Right-coset equivalence `A \ G`: `g₁ ~ g₂ ↔ ∃ a ∈ A, a * g₁ = g₂`. -/
private def rightCosetSetoid {G : Type*} [Group G] (A : Subgroup G) : Setoid G where
  r g₁ g₂ := ∃ a : A, (a : G) * g₁ = g₂
  iseqv :=
    { refl := fun g => ⟨1, one_mul g⟩
      symm := fun ⟨a, ha⟩ => ⟨a⁻¹, by rw [← ha, ← mul_assoc, Subgroup.coe_inv, inv_mul_cancel, one_mul]⟩
      trans := fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨b * a, by rw [Subgroup.coe_mul, mul_assoc, ha, hb]⟩ }

/-- Linear equivalence `IndV A.subtype ρ ≃ₗ[ℂ] (Quotient (rightCosetSetoid A) → W)` using
right-coset representatives `Quotient.out`. -/
private noncomputable def indVCosetEquiv {G W : Type*} [Group G] [Fintype G]
    [AddCommGroup W] [Module ℂ W] (A : Subgroup G) (ρ : Representation ℂ A W) :
    Representation.IndV A.subtype ρ ≃ₗ[ℂ] (Quotient (rightCosetSetoid A) → W) := by
  classical
  let s := rightCosetSetoid A
  let Q := Quotient s
  have hrep : ∀ g : G, ∃ a : A, (a : G) * (Quotient.mk s g).out = g := fun g =>
    Quotient.exact (Quotient.out_eq (Quotient.mk s g))
  let toA : G → A := fun g => (hrep g).choose
  have htoA : ∀ g : G, (toA g : G) * (Quotient.mk s g).out = g := fun g => (hrep g).choose_spec
  let coeffEquiv : MonoidAlgebra ℂ G ≃ₗ[ℂ] (G →₀ ℂ) := MonoidAlgebra.coeffLinearEquiv ℂ
  have hcoeff_single : ∀ g : G,
      coeffEquiv (MonoidAlgebra.single g (1 : ℂ)) = Finsupp.single g (1 : ℂ) := fun _ => rfl
  let baseBilin : MonoidAlgebra ℂ G →ₗ[ℂ] W →ₗ[ℂ] (Q → W) :=
    (Finsupp.lsum ℂ fun g : G =>
      LinearMap.smulRight (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
        (LinearMap.comp (LinearMap.single ℂ (fun _ : Q => W) (Quotient.mk s g))
          (ρ (toA g)⁻¹))).comp coeffEquiv.toLinearMap
  let baseMap : MonoidAlgebra ℂ G ⊗[ℂ] W →ₗ[ℂ] (Q → W) := TensorProduct.lift baseBilin
  have hbase_single : ∀ (g : G) (w : W),
      baseMap (MonoidAlgebra.single g (1 : ℂ) ⊗ₜ[ℂ] w) =
        Pi.single (M := fun _ : Q => W) (Quotient.mk s g) (ρ (toA g)⁻¹ w) := by
    intro g w
    simp [baseMap, baseBilin, hcoeff_single]
  have htoA_mul : ∀ (a : A) (g : G), toA ((a : G) * g) = a * toA g := by
    intro a g
    have hmk : Quotient.mk s ((a : G) * g) = Quotient.mk s g :=
      Quotient.sound ⟨a⁻¹, by rw [← mul_assoc, Subgroup.coe_inv, inv_mul_cancel, one_mul]⟩
    have h1 := htoA ((a : G) * g)
    rw [hmk] at h1
    have h2 : ((a * toA g : A) : G) * (Quotient.mk s g).out = (a : G) * g := by
      rw [Subgroup.coe_mul, mul_assoc, htoA g]
    exact Subtype.ext (mul_right_cancel (h1.trans h2.symm))
  let toFun : Representation.IndV A.subtype ρ →ₗ[ℂ] (Q → W) :=
    Representation.Coinvariants.lift
      (Representation.tprod ((Representation.leftRegular ℂ G).comp A.subtype) ρ)
      baseMap fun a => by
        apply TensorProduct.ext
        apply MonoidAlgebra.lhom_ext'
        intro g
        apply LinearMap.ext_ring
        ext w c
        have hlr : Representation.leftRegular ℂ G (a : G) (MonoidAlgebra.single g (1 : ℂ)) =
            MonoidAlgebra.single ((a : G) * g) (1 : ℂ) := by
          simp [Representation.leftRegular]
        change baseMap (Representation.leftRegular ℂ G (a : G) (MonoidAlgebra.single g 1) ⊗ₜ[ℂ] ρ a w) c =
          baseMap (MonoidAlgebra.single g 1 ⊗ₜ[ℂ] w) c
        rw [hlr, hbase_single, hbase_single]
        have hmk : Quotient.mk s ((a : G) * g) = Quotient.mk s g :=
          Quotient.sound ⟨a⁻¹, by rw [← mul_assoc, Subgroup.coe_inv, inv_mul_cancel, one_mul]⟩
        rw [hmk, htoA_mul, mul_inv_rev, ← Module.End.mul_apply, ← map_mul, mul_assoc,
          inv_mul_cancel, mul_one]
  have htoFun_mk : ∀ (g : G) (w : W),
      toFun (Representation.IndV.mk A.subtype ρ g w) =
        Pi.single (M := fun _ : Q => W) (Quotient.mk s g) (ρ (toA g)⁻¹ w) := by
    intro g w
    exact hbase_single g w
  let invFun : (Q → W) →ₗ[ℂ] Representation.IndV A.subtype ρ :=
    { toFun := fun f => ∑ c : Q, Representation.IndV.mk A.subtype ρ c.out (f c)
      map_add' := fun f₁ f₂ => by
        simp_rw [Pi.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := fun r f => by
        simp_rw [Pi.smul_apply, map_smul, Finset.smul_sum]; rfl }
  have htoA_out : ∀ c : Q, toA c.out = 1 := by
    intro c
    have h1 := htoA c.out
    rw [Quotient.out_eq] at h1
    exact Subtype.ext (mul_right_cancel (h1.trans (one_mul c.out).symm))
  have hmk_mul : ∀ (a : A) (g : G) (w : W),
      Representation.IndV.mk A.subtype ρ ((a : G) * g) (ρ a w) =
        Representation.IndV.mk A.subtype ρ g w := by
    intro a g w
    have hrel := Representation.Coinvariants.mk_self_apply
      (Representation.tprod ((Representation.leftRegular ℂ G).comp A.subtype) ρ) a
      (MonoidAlgebra.single g (1 : ℂ) ⊗ₜ[ℂ] w)
    have hlr : Representation.leftRegular ℂ G (a : G) (MonoidAlgebra.single g (1 : ℂ)) =
        MonoidAlgebra.single ((a : G) * g) (1 : ℂ) := by
      simp [Representation.leftRegular]
    simpa [Representation.IndV.mk, hlr] using hrel
  exact LinearEquiv.ofLinearMap toFun invFun
    (by
      apply LinearMap.ext; intro f; funext c
      change toFun (∑ b : Q, Representation.IndV.mk A.subtype ρ b.out (f b)) c = f c
      rw [map_sum, Finset.sum_apply, Finset.sum_eq_single c]
      · rw [htoFun_mk, Quotient.out_eq, htoA_out, inv_one, map_one, Module.End.one_apply,
          Pi.single_eq_same]
      · intro b _ hb
        rw [htoFun_mk, Quotient.out_eq, Pi.single_eq_of_ne (Ne.symm hb)]
      · intro hmem; exact absurd (Finset.mem_univ c) hmem)
    (by
      refine Representation.IndV.hom_ext A.subtype ρ fun g => ?_
      apply LinearMap.ext; intro w
      change ∑ c : Q, Representation.IndV.mk A.subtype ρ c.out
        (toFun (Representation.IndV.mk A.subtype ρ g w) c) =
        Representation.IndV.mk A.subtype ρ g w
      rw [htoFun_mk, Finset.sum_eq_single (Quotient.mk s g)]
      · rw [Pi.single_eq_same]
        have hmul := hmk_mul (toA g) (Quotient.mk s g).out (ρ (toA g)⁻¹ w)
        rw [htoA g, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one,
          Module.End.one_apply] at hmul
        exact hmul.symm
      · intro c _ hc
        rw [Pi.single_eq_of_ne hc, map_zero]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem)

/-- Character formula for induced representations:
`(Representation.ind A.subtype ρ).character = indChar A ρ.character`. -/
theorem ind_character_eq {G W : Type*} [Group G] [Fintype G]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (A : Subgroup G) [Fintype A] [DecidablePred (· ∈ A)]
    (ρ : Representation ℂ A W) :
    (Representation.ind A.subtype ρ).character = indChar A ρ.character := by
  classical
  funext x
  let s := rightCosetSetoid A
  let Q := Quotient s
  let e := indVCosetEquiv A ρ
  have htrace : (Representation.ind A.subtype ρ).character x =
      LinearMap.trace ℂ (Q → W) (e.conj (Representation.ind A.subtype ρ x)) := by
    unfold Representation.character
    exact (LinearMap.trace_conj' (Representation.ind A.subtype ρ x) e).symm
  rw [htrace]
  let bW := Module.finBasis ℂ W
  let bQW : Module.Basis (Σ _ : Q, Fin (Module.finrank ℂ W)) ℂ (Q → W) :=
    Pi.basis (fun _ : Q => bW)
  rw [LinearMap.trace_eq_matrix_trace ℂ bQW, Matrix.trace, Fintype.sum_sigma]
  have hdiag : ∀ c : Q,
      (∑ i : Fin (Module.finrank ℂ W),
        (LinearMap.toMatrix bQW bQW (e.conj (Representation.ind A.subtype ρ x))).diag ⟨c, i⟩) =
      if hmem : c.out * x * c.out⁻¹ ∈ A then ρ.character ⟨c.out * x * c.out⁻¹, hmem⟩ else 0 := by
    intro c
    have he_inv : ∀ w : W, e.symm (Pi.single (M := fun _ : Q => W) c w) =
        Representation.IndV.mk A.subtype ρ c.out w := by
      intro w
      change ∑ b : Q, Representation.IndV.mk A.subtype ρ b.out
        (Pi.single (M := fun _ : Q => W) c w b) = _
      rw [Finset.sum_eq_single c]
      · simp
      · intro b _ hb; simp [Pi.single_eq_of_ne hb]
      · intro hm; exact absurd (Finset.mem_univ c) hm
    have hconj_single : ∀ w : W,
        e.conj (Representation.ind A.subtype ρ x) (Pi.single (M := fun _ : Q => W) c w) =
          e (Representation.IndV.mk A.subtype ρ (c.out * x⁻¹) w) := by
      intro w
      simp [LinearEquiv.conj_apply, he_inv]
    have hbQW_apply : ∀ (i : Fin (Module.finrank ℂ W)),
        bQW ⟨c, i⟩ = Pi.single (M := fun _ : Q => W) c (bW i) := fun i => by
      simp [bQW, Pi.basis_apply]
    have hcoord : ∀ (f : Q → W) (i : Fin (Module.finrank ℂ W)),
        bQW.repr f ⟨c, i⟩ = bW.repr (f c) i := fun f i => by
      simp [bQW, Pi.basis_repr]
    have htoMat : ∀ i : Fin (Module.finrank ℂ W),
        (LinearMap.toMatrix bQW bQW (e.conj (Representation.ind A.subtype ρ x))).diag ⟨c, i⟩ =
          bW.repr ((e (Representation.IndV.mk A.subtype ρ (c.out * x⁻¹) (bW i))) c) i := by
      intro i
      rw [Matrix.diag_apply, LinearMap.toMatrix_apply, hbQW_apply, hconj_single, hcoord]
    simp_rw [htoMat]
    have hmk_eq : Quotient.mk s (c.out * x⁻¹) = c ↔ c.out * x * c.out⁻¹ ∈ A := by
      have h1 : Quotient.mk s (c.out * x⁻¹) = Quotient.mk s c.out ↔
          ∃ a : A, (a : G) * (c.out * x⁻¹) = c.out :=
        ⟨fun hq => Quotient.exact hq, fun h => Quotient.sound h⟩
      rw [Quotient.out_eq] at h1
      rw [h1]
      constructor
      · rintro ⟨a, ha⟩
        have hmul : c.out * x * c.out⁻¹ = (a : G) := by
          calc c.out * x * c.out⁻¹ = ((a : G) * (c.out * x⁻¹)) * x * c.out⁻¹ := by rw [ha]
            _ = (a : G) := by group
        rw [hmul]; exact a.2
      · intro hmem
        refine ⟨⟨c.out * x * c.out⁻¹, hmem⟩, ?_⟩
        change (c.out * x * c.out⁻¹) * (c.out * x⁻¹) = c.out
        group
    by_cases hmem : c.out * x * c.out⁻¹ ∈ A
    · simp only [hmem, ↓reduceDIte]
      let a : A := ⟨c.out * x * c.out⁻¹, hmem⟩
      have hrel_a : ∀ w : W,
          Representation.IndV.mk A.subtype ρ (c.out * x⁻¹) w =
            Representation.IndV.mk A.subtype ρ c.out (ρ a w) := by
        intro w
        have hmk_mul : ∀ (b : A) (g : G) (u : W),
            Representation.IndV.mk A.subtype ρ ((b : G) * g) (ρ b u) =
              Representation.IndV.mk A.subtype ρ g u := by
          intro b g u
          have hrel := Representation.Coinvariants.mk_self_apply
            (Representation.tprod ((Representation.leftRegular ℂ G).comp A.subtype) ρ) b
            (MonoidAlgebra.single g (1 : ℂ) ⊗ₜ[ℂ] u)
          have hlr : Representation.leftRegular ℂ G (b : G) (MonoidAlgebra.single g (1 : ℂ)) =
              MonoidAlgebra.single ((b : G) * g) (1 : ℂ) := by
            simp [Representation.leftRegular]
          simpa [Representation.IndV.mk, hlr] using hrel
        have hmul : (a : G) * (c.out * x⁻¹) = c.out := by
          change (c.out * x * c.out⁻¹) * (c.out * x⁻¹) = c.out; group
        have hstep := hmk_mul a (c.out * x⁻¹) w
        rw [hmul] at hstep
        exact hstep.symm
      have heval : ∀ i,
          (e (Representation.IndV.mk A.subtype ρ (c.out * x⁻¹) (bW i))) c = ρ a (bW i) := by
        intro i
        rw [hrel_a, ← he_inv, e.apply_symm_apply, Pi.single_eq_same]
      simp_rw [heval]
      unfold Representation.character
      rw [LinearMap.trace_eq_matrix_trace ℂ bW, Matrix.trace]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
    · simp only [hmem, ↓reduceDIte]
      have hne : Quotient.mk s (c.out * x⁻¹) ≠ c := mt hmk_eq.mp hmem
      have hzero : ∀ i, (e (Representation.IndV.mk A.subtype ρ (c.out * x⁻¹) (bW i))) c = 0 := by
        intro i
        let c' := Quotient.mk s (c.out * x⁻¹)
        have hrep' : ∃ a : A, (a : G) * c'.out = c.out * x⁻¹ :=
          Quotient.exact (Quotient.out_eq c')
        rcases hrep' with ⟨a', ha'⟩
        have hmk_mul : ∀ (b : A) (g : G) (u : W),
            Representation.IndV.mk A.subtype ρ ((b : G) * g) (ρ b u) =
              Representation.IndV.mk A.subtype ρ g u := by
          intro b g u
          have hrel := Representation.Coinvariants.mk_self_apply
            (Representation.tprod ((Representation.leftRegular ℂ G).comp A.subtype) ρ) b
            (MonoidAlgebra.single g (1 : ℂ) ⊗ₜ[ℂ] u)
          have hlr : Representation.leftRegular ℂ G (b : G) (MonoidAlgebra.single g (1 : ℂ)) =
              MonoidAlgebra.single ((b : G) * g) (1 : ℂ) := by
            simp [Representation.leftRegular]
          simpa [Representation.IndV.mk, hlr] using hrel
        have hrewrite : Representation.IndV.mk A.subtype ρ (c.out * x⁻¹) (bW i) =
            Representation.IndV.mk A.subtype ρ c'.out (ρ a'⁻¹ (bW i)) := by
          have hstep := hmk_mul a' c'.out (ρ a'⁻¹ (bW i))
          rw [ha', ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one,
            Module.End.one_apply] at hstep
          exact hstep
        have he_inv' : e.symm (Pi.single (M := fun _ : Q => W) c' (ρ a'⁻¹ (bW i))) =
            Representation.IndV.mk A.subtype ρ c'.out (ρ a'⁻¹ (bW i)) := by
          change ∑ b : Q, Representation.IndV.mk A.subtype ρ b.out
            (Pi.single (M := fun _ : Q => W) c' (ρ a'⁻¹ (bW i)) b) = _
          rw [Finset.sum_eq_single c']
          · simp
          · intro b _ hb; simp [Pi.single_eq_of_ne hb]
          · intro hm; exact absurd (Finset.mem_univ c') hm
        rw [hrewrite, ← he_inv', e.apply_symm_apply, Pi.single_eq_of_ne (Ne.symm hne)]
      simp_rw [hzero]
      simp
  simp_rw [hdiag]
  unfold indChar
  have hcardA : (Fintype.card A : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := A)
  rw [eq_comm, inv_mul_eq_iff_eq_mul₀ hcardA]
  let eqv : A × Q ≃ G :=
    { toFun := fun p => (p.1 : G) * p.2.out
      invFun := fun g =>
        (⟨g * (Quotient.mk s g).out⁻¹, by
          rcases Quotient.exact (Quotient.out_eq (Quotient.mk s g)) with ⟨a, ha⟩
          have hga : g * (Quotient.mk s g).out⁻¹ = (a : G) := by
            calc g * (Quotient.mk s g).out⁻¹
                = ((a : G) * (Quotient.mk s g).out) * (Quotient.mk s g).out⁻¹ := by rw [ha]
              _ = (a : G) := by group
          rw [hga]; exact a.2⟩, Quotient.mk s g)
      left_inv := fun ⟨a, c⟩ => by
        have hmk : Quotient.mk s ((a : G) * c.out) = c :=
          (Quotient.sound (s := s) ⟨a⁻¹, by rw [← mul_assoc, Subgroup.coe_inv, inv_mul_cancel, one_mul]⟩).trans
            (Quotient.out_eq c)
        apply Prod.ext
        · apply Subtype.ext
          change (a : G) * c.out * (Quotient.mk s ((a : G) * c.out)).out⁻¹ = (a : G)
          rw [hmk]; group
        · exact hmk
      right_inv := fun g => by
        change g * (Quotient.mk s g).out⁻¹ * (Quotient.mk s g).out = g
        group }
  rw [← Fintype.sum_equiv eqv _ _ (fun _ => rfl), Fintype.sum_prod_type_right]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hconst : ∀ a : A,
      (if h : (a : G) * c.out * x * ((a : G) * c.out)⁻¹ ∈ A then
        ρ.character ⟨(a : G) * c.out * x * ((a : G) * c.out)⁻¹, h⟩ else 0) =
      (if h : c.out * x * c.out⁻¹ ∈ A then ρ.character ⟨c.out * x * c.out⁻¹, h⟩ else 0) := by
    intro a
    have hconj_eq : (a : G) * c.out * x * ((a : G) * c.out)⁻¹ =
        (a : G) * (c.out * x * c.out⁻¹) * (a : G)⁻¹ := by group
    by_cases hmem : c.out * x * c.out⁻¹ ∈ A
    · have hmem' : (a : G) * c.out * x * ((a : G) * c.out)⁻¹ ∈ A := by
        rw [hconj_eq]
        exact A.mul_mem (A.mul_mem a.2 hmem) (A.inv_mem a.2)
      simp only [hmem', hmem, ↓reduceDIte]
      have hsub : (⟨(a : G) * c.out * x * ((a : G) * c.out)⁻¹, hmem'⟩ : A) =
          a * ⟨c.out * x * c.out⁻¹, hmem⟩ * a⁻¹ := by
        apply Subtype.ext; simpa [Subgroup.coe_mul, Subgroup.coe_inv] using hconj_eq
      rw [hsub, Representation.char_conj]
    · have hmem' : ¬ ((a : G) * c.out * x * ((a : G) * c.out)⁻¹ ∈ A) := by
        intro h
        rw [hconj_eq] at h
        apply hmem
        have : c.out * x * c.out⁻¹ =
            (a : G)⁻¹ * ((a : G) * (c.out * x * c.out⁻¹) * (a : G)⁻¹) * (a : G) := by group
        rw [this]
        exact A.mul_mem (A.mul_mem (A.inv_mem a.2) h) a.2
      simp only [hmem', hmem, ↓reduceDIte]
  refine (Finset.sum_congr rfl fun a _ => hconst a).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-! ### Part 2: Linear Extension of Additive Iso-Invariant Functionals on `ClassFunc G` -/

/-- Carrier of an irreducible `ℂ[G]`-representation living in `Type` (as a quotient of `ℂ[G]`). -/
private structure IrredQuot (G : Type) [Group G] [Fintype G] where
  M : Submodule (MonoidAlgebra ℂ G) (MonoidAlgebra ℂ G)
  hSimple : IsSimpleModule (MonoidAlgebra ℂ G) (MonoidAlgebra ℂ G ⧸ M)

private noncomputable def IrredQuot.rep {G : Type} [Group G] [Fintype G] (q : IrredQuot G) :
    Representation ℂ G (MonoidAlgebra ℂ G ⧸ q.M) where
  toFun g :=
    { toFun := fun x => MonoidAlgebra.single g (1 : ℂ) • x
      map_add' := fun x y => smul_add _ x y
      map_smul' := fun c x => by
        change MonoidAlgebra.single g (1 : ℂ) • (c • x) =
          c • (MonoidAlgebra.single g (1 : ℂ) • x)
        rw [smul_comm] }
  map_one' := by
    apply LinearMap.ext; intro x
    change MonoidAlgebra.single (1 : G) (1 : ℂ) • x = x
    have h1 : (MonoidAlgebra.single (1 : G) (1 : ℂ) : MonoidAlgebra ℂ G) = 1 := rfl
    rw [h1, one_smul]
  map_mul' g₁ g₂ := by
    apply LinearMap.ext; intro x
    change MonoidAlgebra.single (g₁ * g₂) (1 : ℂ) • x =
      MonoidAlgebra.single g₁ (1 : ℂ) • (MonoidAlgebra.single g₂ (1 : ℂ) • x)
    rw [smul_smul, MonoidAlgebra.single_mul_single, one_mul]

private instance IrredQuot.instFinDim {G : Type} [Group G] [Fintype G] (q : IrredQuot G) :
    FiniteDimensional ℂ (MonoidAlgebra ℂ G ⧸ q.M) := by
  have : FiniteDimensional ℂ (MonoidAlgebra ℂ G) :=
    Module.Finite.equiv
      ((MonoidAlgebra.coeffLinearEquiv ℂ).trans (Finsupp.linearEquivFunOnFinite ℂ ℂ G)).symm
  exact Module.Finite.of_surjective (Submodule.mkQ (q.M.restrictScalars ℂ))
    (Submodule.mkQ_surjective _)

private lemma IrredQuot.isIrreducible {G : Type} [Group G] [Fintype G] (q : IrredQuot G) :
    q.rep.IsIrreducible := by
  rw [Representation.irreducible_iff_isSimpleModule_asModule]
  let e : q.rep.asModule ≃ₗ[MonoidAlgebra ℂ G] (MonoidAlgebra ℂ G ⧸ q.M) :=
    { toFun := fun x => q.rep.asModuleEquiv x
      map_add' := fun _ _ => map_add q.rep.asModuleEquiv _ _
      map_smul' := fun m x => by
        refine MonoidAlgebra.induction_on
          (motive := fun m => q.rep.asModuleEquiv (m • x) = m • q.rep.asModuleEquiv x) m ?_ ?_ ?_
        · intro g
          rw [MonoidAlgebra.of_apply, Representation.asModuleEquiv_map_smul,
            Representation.asAlgebraHom_single, one_smul]
          rfl
        · intro a b ha hb; simp only [add_smul, map_add, ha, hb]
        · intro c a ha
          change q.rep.asModuleEquiv ((c • a) • x) = (c • a) • q.rep.asModuleEquiv x
          rw [smul_assoc, smul_assoc, map_smul, ha]
      invFun := fun x => q.rep.asModuleEquiv.symm x
      left_inv := fun x => q.rep.asModuleEquiv.symm_apply_apply x
      right_inv := fun x => q.rep.asModuleEquiv.apply_symm_apply x }
  have : IsSimpleModule (MonoidAlgebra ℂ G) (MonoidAlgebra ℂ G ⧸ q.M) := q.hSimple
  have : Nontrivial (MonoidAlgebra ℂ G ⧸ q.M) := q.hSimple.nontrivial
  have : Nontrivial q.rep.asModule := e.symm.injective.nontrivial
  exact
    { exists_pair_ne := ⟨⊥, ⊤, bot_ne_top⟩
      eq_bot_or_eq_top := fun T => by
        rcases q.hSimple.eq_bot_or_eq_top (T.map e.toLinearMap) with hbot | htop
        · left
          rw [Submodule.eq_bot_iff]
          intro x hx
          have : e x = 0 := by
            have hmem : e x ∈ T.map e.toLinearMap := ⟨x, hx, rfl⟩
            rw [hbot] at hmem; exact hmem
          exact e.injective (this.trans (map_zero e).symm)
        · right
          rw [eq_top_iff]
          intro x _
          have hmem : e x ∈ T.map e.toLinearMap := htop.symm ▸ Submodule.mem_top
          rcases hmem with ⟨y, hyT, hyx⟩
          exact (e.injective hyx) ▸ hyT }

/-- Every irreducible finite-dim `ℂ`-representation of `G` is isomorphic to `q.rep` for some `q : IrredQuot G`. -/
private lemma exists_irredQuot_equiv {G W : Type} [Group G] [Fintype G]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (τ : Representation ℂ G W) (hτ : τ.IsIrreducible) :
    ∃ q : IrredQuot G, Nonempty (τ.Equiv q.rep) := by
  have hS : IsSimpleModule (MonoidAlgebra ℂ G) τ.asModule :=
    (Representation.irreducible_iff_isSimpleModule_asModule τ).mp hτ
  have : Nontrivial τ.asModule := hS.nontrivial
  obtain ⟨x, hx⟩ := exists_ne (0 : τ.asModule)
  let φ : MonoidAlgebra ℂ G →ₗ[MonoidAlgebra ℂ G] τ.asModule :=
    LinearMap.toSpanSingleton (MonoidAlgebra ℂ G) τ.asModule x
  have hsurj : Function.Surjective φ := by
    rw [← LinearMap.range_eq_top]
    rcases hS.eq_bot_or_eq_top (LinearMap.range φ) with hbot | htop
    · exfalso
      have hmem : x ∈ LinearMap.range φ := ⟨1, one_smul _ x⟩
      rw [hbot, Submodule.mem_bot] at hmem
      exact hx hmem
    · exact htop
  let eQuot : (MonoidAlgebra ℂ G ⧸ LinearMap.ker φ) ≃ₗ[MonoidAlgebra ℂ G] τ.asModule :=
    φ.quotKerEquivOfSurjective hsurj
  have hQsimple : IsSimpleModule (MonoidAlgebra ℂ G) (MonoidAlgebra ℂ G ⧸ LinearMap.ker φ) := by
    have : Nontrivial (MonoidAlgebra ℂ G ⧸ LinearMap.ker φ) := eQuot.symm.injective.nontrivial
    exact
      { exists_pair_ne := ⟨⊥, ⊤, bot_ne_top⟩
        eq_bot_or_eq_top := fun T => by
          rcases hS.eq_bot_or_eq_top (T.map eQuot.toLinearMap) with hbot | htop
          · left
            rw [Submodule.eq_bot_iff]
            intro z hz
            have : eQuot z = 0 := by
              have hmem : eQuot z ∈ T.map eQuot.toLinearMap := ⟨z, hz, rfl⟩
              rw [hbot] at hmem; exact hmem
            exact eQuot.injective (this.trans (map_zero eQuot).symm)
          · right
            rw [eq_top_iff]
            intro z _
            have hmem : eQuot z ∈ T.map eQuot.toLinearMap := htop.symm ▸ Submodule.mem_top
            rcases hmem with ⟨y, hyT, hyz⟩
            exact (eQuot.injective hyz) ▸ hyT }
  let q : IrredQuot G := ⟨LinearMap.ker φ, hQsimple⟩
  let eLin : W ≃ₗ[ℂ] (MonoidAlgebra ℂ G ⧸ q.M) :=
    { toFun := fun w => eQuot.symm (τ.asModuleEquiv.symm w)
      map_add' := fun _ _ => by simp
      map_smul' := fun c w => by
        change eQuot.symm (τ.asModuleEquiv.symm (c • w)) = c • eQuot.symm (τ.asModuleEquiv.symm w)
        rw [map_smul]
        rw [← algebraMap_smul (MonoidAlgebra ℂ G) c (τ.asModuleEquiv.symm w),
          ← algebraMap_smul (MonoidAlgebra ℂ G) c (eQuot.symm (τ.asModuleEquiv.symm w)),
          eQuot.symm.map_smul]
      invFun := fun z => τ.asModuleEquiv (eQuot z)
      left_inv := fun w => by simp
      right_inv := fun z => by simp }
  refine ⟨q, ⟨Representation.Equiv.mk eLin fun g => ?_⟩⟩
  apply LinearMap.ext
  intro w
  change eQuot.symm (τ.asModuleEquiv.symm (τ g w)) =
    MonoidAlgebra.single g (1 : ℂ) • eQuot.symm (τ.asModuleEquiv.symm w)
  have hsm : τ.asModuleEquiv.symm (τ g w) = MonoidAlgebra.single g (1 : ℂ) • τ.asModuleEquiv.symm w := by
    apply τ.asModuleEquiv.injective
    rw [LinearEquiv.apply_symm_apply, Representation.asModuleEquiv_map_smul,
      Representation.asAlgebraHom_single, one_smul, LinearEquiv.apply_symm_apply]
  rw [hsm, eQuot.symm.map_smul]

/-- **Linear extension on `ClassFunc G` (Section 5, NO fractional `L`-powers):**
For ANY additive, isomorphism-invariant integer functional `F` on finite-dim complex
representations of a finite group `G`, there exists a `ℂ`-linear map `L : ClassFunc G →ₗ[ℂ] ℂ`
such that `L ⟨ρ.character, _⟩ = (F ρ : ℂ)` for EVERY finite-dim complex rep `ρ` of `G`. -/
theorem exists_linear_extension_on_classFunc {G : Type} [Group G] [Fintype G]
    (F : ∀ {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W],
      Representation ℂ G W → ℤ)
    (hF_iso : ∀ {W₁ W₂ : Type} [AddCommGroup W₁] [Module ℂ W₁] [FiniteDimensional ℂ W₁]
      [AddCommGroup W₂] [Module ℂ W₂] [FiniteDimensional ℂ W₂]
      {ρ₁ : Representation ℂ G W₁} {ρ₂ : Representation ℂ G W₂},
      ρ₁.Equiv ρ₂ → F ρ₁ = F ρ₂)
    (hF_prod : ∀ {W₁ W₂ : Type} [AddCommGroup W₁] [Module ℂ W₁] [FiniteDimensional ℂ W₁]
      [AddCommGroup W₂] [Module ℂ W₂] [FiniteDimensional ℂ W₂]
      (ρ₁ : Representation ℂ G W₁) (ρ₂ : Representation ℂ G W₂),
      F (ρ₁.prod ρ₂) = F ρ₁ + F ρ₂) :
    ∃ L : ClassFunc G →ₗ[ℂ] ℂ,
      ∀ {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
        (ρ : Representation ℂ G W),
        L ⟨ρ.character, fun g h => Representation.char_conj ρ g h⟩ = (F ρ : ℂ) := by
  classical
  have : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (by
    rw [Nat.card_eq_fintype_card]; exact_mod_cast Fintype.card_ne_zero (α := G))
  let S_char : Set (G → ℂ) := Set.range (fun q : IrredQuot G => q.rep.character)
  have hlinIndep : LinearIndependent ℂ (fun χ : S_char => (χ : G → ℂ)) := by
    rw [linearIndependent_iff']
    intro s c hsum χ hχ
    rcases χ.2 with ⟨q, hq⟩
    have : q.rep.IsIrreducible := q.isIrreducible
    have hpair : (Nat.card G : ℂ)⁻¹ * ∑ g : G, (∑ ψ ∈ s, c ψ • (ψ : G → ℂ)) g * q.rep.character g⁻¹ = 0 := by
      rw [hsum]; simp
    simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum] at hpair
    rw [Finset.sum_comm] at hpair
    simp_rw [← Finset.mul_sum] at hpair
    have hterm : ∀ ψ ∈ s,
        (Nat.card G : ℂ)⁻¹ * ∑ g : G, c ψ * (ψ : G → ℂ) g * q.rep.character g⁻¹ =
          if ψ = χ then c χ else 0 := by
      intro ψ _
      rcases ψ.2 with ⟨q', hq'⟩
      have : q'.rep.IsIrreducible := q'.isIrreducible
      have hfactor : (Nat.card G : ℂ)⁻¹ * ∑ g : G, c ψ * (ψ : G → ℂ) g * q.rep.character g⁻¹ =
          c ψ * ((Nat.card G : ℂ)⁻¹ * ∑ g : G, q'.rep.character g * q.rep.character g⁻¹) := by
        rw [← hq', Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun g _ => by ring
      rw [hfactor, Representation.char_orthonormal q'.rep q.rep]
      by_cases hψχ : ψ = χ
      · subst hψχ
        have heq_char : q'.rep.character = q.rep.character := hq'.trans hq.symm
        have hne : Nonempty (q.rep.Equiv q'.rep) := by
          have h1 := Representation.char_orthonormal q'.rep q.rep
          have h2 := Representation.char_orthonormal q.rep q.rep
          have hrefl : Nonempty (q.rep.Equiv q.rep) := ⟨Representation.Equiv.refl q.rep⟩
          simp only [hrefl, ↓reduceIte] at h2
          rw [heq_char, h2] at h1
          by_contra hemp
          simp only [hemp, ↓reduceIte] at h1
          exact one_ne_zero h1
        simp [hne]
      · have hemp : ¬ Nonempty (q.rep.Equiv q'.rep) := by
          rintro ⟨e⟩
          apply hψχ
          apply Subtype.ext
          exact hq'.symm.trans ((Representation.char_iso e).symm.trans hq)
        simp [hψχ, hemp]
    rw [Finset.mul_sum] at hpair
    rw [Finset.sum_congr rfl hterm] at hpair
    simpa [hχ] using hpair
  have hfin : S_char.Finite := hlinIndep.setFinite
  let irrChars : Finset (G → ℂ) := hfin.toFinset
  have hmem_irr : ∀ χ : G → ℂ, χ ∈ irrChars ↔ ∃ q : IrredQuot G, q.rep.character = χ := by
    intro χ; simp [irrChars, S_char]
  let repOf : ∀ χ : G → ℂ, χ ∈ irrChars → IrredQuot G :=
    fun χ hχ => ((hmem_irr χ).mp hχ).choose
  have hrepOf_char : ∀ (χ : G → ℂ) (hχ : χ ∈ irrChars), (repOf χ hχ).rep.character = χ :=
    fun χ hχ => ((hmem_irr χ).mp hχ).choose_spec
  let L : ClassFunc G →ₗ[ℂ] ℂ :=
    { toFun := fun f =>
        ∑ χ ∈ irrChars.attach,
          (F (repOf χ.1 χ.2).rep : ℂ) *
            ((Nat.card G : ℂ)⁻¹ * ∑ g : G, (f : G → ℂ) g * χ.1 g⁻¹)
      map_add' := fun f₁ f₂ => by
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun χ _ => ?_
        have hsum : (∑ g : G, ((f₁ + f₂ : ClassFunc G) : G → ℂ) g * χ.1 g⁻¹) =
            (∑ g : G, (f₁ : G → ℂ) g * χ.1 g⁻¹) + (∑ g : G, (f₂ : G → ℂ) g * χ.1 g⁻¹) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun g _ => ?_
          change ((f₁ : G → ℂ) g + (f₂ : G → ℂ) g) * χ.1 g⁻¹ = _
          ring
        rw [hsum]; ring
      map_smul' := fun c f => by
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun χ _ => ?_
        have hsum : (∑ g : G, ((c • f : ClassFunc G) : G → ℂ) g * χ.1 g⁻¹) =
            c * ∑ g : G, (f : G → ℂ) g * χ.1 g⁻¹ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun g _ => ?_
          change (c * (f : G → ℂ) g) * χ.1 g⁻¹ = _
          ring
        rw [hsum]; ring }
  refine ⟨L, ?_⟩
  have hL_irred : ∀ {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
      (τ : Representation ℂ G W), τ.IsIrreducible →
      L ⟨τ.character, fun g h => Representation.char_conj τ g h⟩ = (F τ : ℂ) := by
    intro W _ _ _ τ hτ
    have : τ.IsIrreducible := hτ
    obtain ⟨q₀, ⟨e₀⟩⟩ := exists_irredQuot_equiv τ hτ
    have hχ₀_mem : q₀.rep.character ∈ irrChars := (hmem_irr _).mpr ⟨q₀, rfl⟩
    let χ₀ : {x // x ∈ irrChars} := ⟨q₀.rep.character, hχ₀_mem⟩
    have hτ_eq_repOf : Nonempty (τ.Equiv (repOf χ₀.1 χ₀.2).rep) := by
      have : (repOf χ₀.1 χ₀.2).rep.IsIrreducible := (repOf χ₀.1 χ₀.2).isIrreducible
      have h1 := Representation.char_orthonormal τ (repOf χ₀.1 χ₀.2).rep
      have h2 := Representation.char_orthonormal τ τ
      have hrefl : Nonempty (τ.Equiv τ) := ⟨Representation.Equiv.refl τ⟩
      simp only [hrefl, ↓reduceIte] at h2
      have hchar_eq : (repOf χ₀.1 χ₀.2).rep.character = τ.character :=
        (hrepOf_char χ₀.1 χ₀.2).trans (Representation.char_iso e₀).symm
      rw [hchar_eq, h2] at h1
      by_contra hemp
      have hemp' : ¬ Nonempty ((repOf χ₀.1 χ₀.2).rep.Equiv τ) := fun ⟨e⟩ => hemp ⟨e.symm⟩
      simp only [hemp', ↓reduceIte] at h1
      exact one_ne_zero h1
    rcases hτ_eq_repOf with ⟨eRep⟩
    change ∑ χ ∈ irrChars.attach,
      (F (repOf χ.1 χ.2).rep : ℂ) *
        ((Nat.card G : ℂ)⁻¹ * ∑ g : G, τ.character g * χ.1 g⁻¹) = (F τ : ℂ)
    rw [Finset.sum_eq_single χ₀]
    · have : (repOf χ₀.1 χ₀.2).rep.IsIrreducible := (repOf χ₀.1 χ₀.2).isIrreducible
      have hpair : (Nat.card G : ℂ)⁻¹ * ∑ g : G, τ.character g * χ₀.1 g⁻¹ =
          (Nat.card G : ℂ)⁻¹ * ∑ g : G, τ.character g * (repOf χ₀.1 χ₀.2).rep.character g⁻¹ := by
        rw [hrepOf_char χ₀.1 χ₀.2]
      have hneRep : Nonempty ((repOf χ₀.1 χ₀.2).rep.Equiv τ) := ⟨eRep.symm⟩
      rw [hpair, Representation.char_orthonormal τ (repOf χ₀.1 χ₀.2).rep]
      simp only [hneRep, ↓reduceIte, mul_one, hF_iso eRep]
    · intro χ _ hne
      have : (repOf χ.1 χ.2).rep.IsIrreducible := (repOf χ.1 χ.2).isIrreducible
      have hpair : (Nat.card G : ℂ)⁻¹ * ∑ g : G, τ.character g * χ.1 g⁻¹ =
          (Nat.card G : ℂ)⁻¹ * ∑ g : G, τ.character g * (repOf χ.1 χ.2).rep.character g⁻¹ := by
        rw [hrepOf_char χ.1 χ.2]
      rw [hpair, Representation.char_orthonormal τ (repOf χ.1 χ.2).rep]
      have hemp : ¬ Nonempty ((repOf χ.1 χ.2).rep.Equiv τ) := by
        rintro ⟨e⟩
        apply hne
        apply Subtype.ext
        exact (hrepOf_char χ.1 χ.2).symm.trans ((Representation.char_iso e).trans (Representation.char_iso e₀))
      simp [hemp]
    · intro hm; exact absurd (Finset.mem_attach _ _) hm
  suffices ∀ n : ℕ, ∀ {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
      (ρ : Representation ℂ G W), Module.finrank ℂ W = n →
      L ⟨ρ.character, fun g h => Representation.char_conj ρ g h⟩ = (F ρ : ℂ) by
    intro W _ _ _ ρ
    exact this (Module.finrank ℂ W) ρ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W _ _ _ ρ hdim
    by_cases hn0 : n = 0
    · subst hn0
      have : Subsingleton W := Module.finrank_zero_iff.mp hdim
      have hchar0 : (⟨ρ.character, fun g h => Representation.char_conj ρ g h⟩ : ClassFunc G) = 0 := by
        ext g
        change LinearMap.trace ℂ W (ρ g) = 0
        have : ρ g = 0 := Subsingleton.elim _ _
        rw [this, map_zero]
      rw [hchar0, map_zero]
      have eSelf : ρ.Equiv (ρ.prod ρ) :=
        Representation.Equiv.mk
          { toFun := fun w => (w, w)
            map_add' := fun _ _ => Subsingleton.elim _ _
            map_smul' := fun _ _ => Subsingleton.elim _ _
            invFun := fun p => p.1
            left_inv := fun _ => Subsingleton.elim _ _
            right_inv := fun _ => Subsingleton.elim _ _ }
          (fun _ => Subsingleton.elim _ _)
      have hF0 : F ρ = F ρ + F ρ := (hF_iso eSelf).trans (hF_prod ρ ρ)
      have : F ρ = 0 := by omega
      simp [this]
    · have hpos : 0 < Module.finrank ℂ W := by omega
      have : Nontrivial W := Module.nontrivial_of_finrank_pos hpos
      have : Nontrivial ρ.asModule := ρ.asModuleEquiv.symm.injective.nontrivial
      have : FiniteDimensional ℂ ρ.asModule := Module.Finite.equiv ρ.asModuleEquiv.symm
      have hex_min : ∃ S : Submodule (MonoidAlgebra ℂ G) ρ.asModule,
          S ≠ ⊥ ∧ ∀ T : Submodule (MonoidAlgebra ℂ G) ρ.asModule, T ≤ S → T = ⊥ ∨ T = S := by
        let P : ℕ → Prop := fun k =>
          ∃ S : Submodule (MonoidAlgebra ℂ G) ρ.asModule,
            S ≠ ⊥ ∧ Module.finrank ℂ (S.restrictScalars ℂ) = k
        have hP : ∃ k, P k := ⟨Module.finrank ℂ W, ⊤, top_ne_bot, by
          have e : ((⊤ : Submodule (MonoidAlgebra ℂ G) ρ.asModule).restrictScalars ℂ) ≃ₗ[ℂ] W :=
            (Submodule.topEquiv (R := ℂ) (M := ρ.asModule)).trans ρ.asModuleEquiv
          exact e.finrank_eq⟩
        set k₀ := Nat.find hP
        obtain ⟨S, hSne, hSdim⟩ := Nat.find_spec hP
        refine ⟨S, hSne, fun T hTS => ?_⟩
        by_cases hT0 : T = ⊥
        · exact Or.inl hT0
        · right
          have hTdim_le : Module.finrank ℂ (T.restrictScalars ℂ) ≤
              Module.finrank ℂ (S.restrictScalars ℂ) :=
            Submodule.finrank_mono (show T.restrictScalars ℂ ≤ S.restrictScalars ℂ from hTS)
          have hTdim_ge : k₀ ≤ Module.finrank ℂ (T.restrictScalars ℂ) :=
            Nat.find_min' hP ⟨T, hT0, rfl⟩
          have hEqR : T.restrictScalars ℂ = S.restrictScalars ℂ :=
            Submodule.eq_of_le_of_finrank_eq (show T.restrictScalars ℂ ≤ S.restrictScalars ℂ from hTS)
              (le_antisymm hTdim_le (hSdim.symm ▸ hTdim_ge))
          ext x
          exact SetLike.ext_iff.mp hEqR x
      obtain ⟨S, hSne, hSmin⟩ := hex_min
      have hNS : Nontrivial S := by
        rw [nontrivial_iff_exists_ne 0]
        obtain ⟨x, hxS, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hSne
        exact ⟨⟨x, hxS⟩, fun h => hx0 (congr_arg Subtype.val h)⟩
      have hSsimple : IsSimpleModule (MonoidAlgebra ℂ G) S :=
        { exists_pair_ne := ⟨⊥, ⊤, bot_ne_top⟩
          eq_bot_or_eq_top := fun T => by
            rcases hSmin (T.map S.subtype) (by rintro _ ⟨x, _, rfl⟩; exact x.2) with hbot | htop
            · left
              rw [Submodule.eq_bot_iff]; intro x hx
              have hmem : (x : ρ.asModule) ∈ T.map S.subtype := ⟨x, hx, rfl⟩
              rw [hbot, Submodule.mem_bot] at hmem; exact Subtype.ext hmem
            · right
              rw [eq_top_iff]; intro x _
              have hxS : (x : ρ.asModule) ∈ T.map S.subtype := htop.symm ▸ x.2
              rcases hxS with ⟨y, hyT, hyx⟩
              exact (Subtype.ext hyx) ▸ hyT }
      have hSS : IsSemisimpleModule (MonoidAlgebra ℂ G) ρ.asModule := inferInstance
      obtain ⟨Q, hSQ⟩ := hSS.exists_isCompl S
      let ρS : Representation ℂ G (S.restrictScalars ℂ) :=
        { toFun := fun g =>
            { toFun := fun x => ⟨MonoidAlgebra.single g (1 : ℂ) • x.1, S.smul_mem _ x.2⟩
              map_add' := fun x y => Subtype.ext (smul_add _ x.1 y.1)
              map_smul' := fun c x => Subtype.ext (by
                change MonoidAlgebra.single g (1 : ℂ) • (c • x.1) =
                  c • (MonoidAlgebra.single g (1 : ℂ) • x.1)
                rw [smul_comm]) }
          map_one' := by
            ext x; exact congr_arg Subtype.val (Subtype.ext (one_smul (MonoidAlgebra ℂ G) x.1))
          map_mul' := fun g₁ g₂ => by
            ext x
            change (MonoidAlgebra.single (g₁ * g₂) (1 : ℂ)) • x.1 =
              (MonoidAlgebra.single g₁ (1 : ℂ)) • ((MonoidAlgebra.single g₂ (1 : ℂ)) • x.1)
            rw [smul_smul, MonoidAlgebra.single_mul_single, one_mul] }
      let ρQ : Representation ℂ G (Q.restrictScalars ℂ) :=
        { toFun := fun g =>
            { toFun := fun x => ⟨MonoidAlgebra.single g (1 : ℂ) • x.1, Q.smul_mem _ x.2⟩
              map_add' := fun x y => Subtype.ext (smul_add _ x.1 y.1)
              map_smul' := fun c x => Subtype.ext (by
                change MonoidAlgebra.single g (1 : ℂ) • (c • x.1) =
                  c • (MonoidAlgebra.single g (1 : ℂ) • x.1)
                rw [smul_comm]) }
          map_one' := by
            ext x; exact congr_arg Subtype.val (Subtype.ext (one_smul (MonoidAlgebra ℂ G) x.1))
          map_mul' := fun g₁ g₂ => by
            ext x
            change (MonoidAlgebra.single (g₁ * g₂) (1 : ℂ)) • x.1 =
              (MonoidAlgebra.single g₁ (1 : ℂ)) • ((MonoidAlgebra.single g₂ (1 : ℂ)) • x.1)
            rw [smul_smul, MonoidAlgebra.single_mul_single, one_mul] }
      have : FiniteDimensional ℂ (S.restrictScalars ℂ) := inferInstance
      have : FiniteDimensional ℂ (Q.restrictScalars ℂ) := inferInstance
      have hρS_irr : ρS.IsIrreducible := by
        rw [Representation.irreducible_iff_isSimpleModule_asModule]
        let eSmod : ρS.asModule ≃ₗ[MonoidAlgebra ℂ G] S :=
          { toFun := fun x => ρS.asModuleEquiv x
            map_add' := fun _ _ => map_add ρS.asModuleEquiv _ _
            map_smul' := fun m x => by
              refine MonoidAlgebra.induction_on
                (motive := fun m => ρS.asModuleEquiv (m • x) = m • ρS.asModuleEquiv x) m ?_ ?_ ?_
              · intro g
                rw [MonoidAlgebra.of_apply, Representation.asModuleEquiv_map_smul,
                  Representation.asAlgebraHom_single, one_smul]
                rfl
              · intro a b ha hb; simp only [add_smul, map_add, ha, hb]
              · intro c a ha
                change ρS.asModuleEquiv ((c • a) • x) = (c • a) • ρS.asModuleEquiv x
                rw [smul_assoc, smul_assoc, map_smul, ha]
            invFun := fun x => ρS.asModuleEquiv.symm x
            left_inv := fun x => ρS.asModuleEquiv.symm_apply_apply x
            right_inv := fun x => ρS.asModuleEquiv.apply_symm_apply x }
        have : Nontrivial ρS.asModule := eSmod.symm.injective.nontrivial
        exact
          { exists_pair_ne := ⟨⊥, ⊤, bot_ne_top⟩
            eq_bot_or_eq_top := fun T => by
              rcases hSsimple.eq_bot_or_eq_top (T.map eSmod.toLinearMap) with hbot | htop
              · left
                rw [Submodule.eq_bot_iff]; intro x hx
                have : eSmod x = 0 := by
                  have hmem : eSmod x ∈ T.map eSmod.toLinearMap := ⟨x, hx, rfl⟩
                  rw [hbot] at hmem; exact hmem
                exact eSmod.injective (this.trans (map_zero eSmod).symm)
              · right
                rw [eq_top_iff]; intro x _
                have hmem : eSmod x ∈ T.map eSmod.toLinearMap := htop.symm ▸ Submodule.mem_top
                rcases hmem with ⟨y, hyT, hyx⟩
                exact (eSmod.injective hyx) ▸ hyT }
      let eProdM : (S × Q) ≃ₗ[MonoidAlgebra ℂ G] ρ.asModule :=
        Submodule.prodEquivOfIsCompl S Q hSQ
      let eProdLin : (S.restrictScalars ℂ × Q.restrictScalars ℂ) ≃ₗ[ℂ] W :=
        { toFun := fun p => ρ.asModuleEquiv (eProdM (p.1, p.2))
          map_add' := fun p₁ p₂ => by
            let a : S × Q := (p₁.1, p₁.2)
            let b : S × Q := (p₂.1, p₂.2)
            change ρ.asModuleEquiv (eProdM (a + b)) =
              ρ.asModuleEquiv (eProdM a) + ρ.asModuleEquiv (eProdM b)
            rw [map_add, map_add]
          map_smul' := fun c p => by
            let a : S × Q := (p.1, p.2)
            change ρ.asModuleEquiv (eProdM (c • a)) = c • ρ.asModuleEquiv (eProdM a)
            have h1 : eProdM (c • a) = c • eProdM a := by
              rw [← algebraMap_smul (MonoidAlgebra ℂ G) c a,
                ← algebraMap_smul (MonoidAlgebra ℂ G) c (eProdM a), eProdM.map_smul]
            rw [h1, map_smul]
          invFun := fun w =>
            let pq := eProdM.symm (ρ.asModuleEquiv.symm w)
            (pq.1, pq.2)
          left_inv := fun p => by
            have h1 : eProdM.symm (ρ.asModuleEquiv.symm
                (ρ.asModuleEquiv (eProdM (p.1, p.2)))) = (p.1, p.2) := by
              rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]; rfl
            exact Prod.ext (congr_arg Prod.fst h1) (congr_arg Prod.snd h1)
          right_inv := fun w => by simp }
      let eProd : (ρS.prod ρQ).Equiv ρ :=
        Representation.Equiv.mk eProdLin fun g => by
          apply LinearMap.ext
          rintro ⟨⟨s, hs⟩, ⟨q, hq⟩⟩
          change ρ.asModuleEquiv (eProdM (MonoidAlgebra.single g (1 : ℂ) • (⟨s, hs⟩ : S),
            MonoidAlgebra.single g (1 : ℂ) • (⟨q, hq⟩ : Q))) =
            ρ g (ρ.asModuleEquiv (eProdM ((⟨s, hs⟩ : S), (⟨q, hq⟩ : Q))))
          rw [← Prod.smul_mk, eProdM.map_smul, Representation.asModuleEquiv_map_smul,
            Representation.asAlgebraHom_single, one_smul]
      have : Nontrivial (S.restrictScalars ℂ) := hNS
      have hdimS_pos : 0 < Module.finrank ℂ (S.restrictScalars ℂ) := Module.finrank_pos
      have hdim_sum : Module.finrank ℂ (S.restrictScalars ℂ) +
          Module.finrank ℂ (Q.restrictScalars ℂ) = n := by
        rw [← hdim, ← eProd.toLinearEquiv.finrank_eq, Module.finrank_prod]
      have hdimQ_lt : Module.finrank ℂ (Q.restrictScalars ℂ) < n := by omega
      have hchar_split :
          (⟨ρ.character, fun g h => Representation.char_conj ρ g h⟩ : ClassFunc G) =
          ⟨ρS.character, fun g h => Representation.char_conj ρS g h⟩ +
          ⟨ρQ.character, fun g h => Representation.char_conj ρQ g h⟩ := by
        ext g
        change ρ.character g = ρS.character g + ρQ.character g
        rw [← Representation.char_iso eProd]
        unfold Representation.character
        exact LinearMap.trace_prodMap' (ρS g) (ρQ g)
      rw [hchar_split, map_add, hL_irred ρS hρS_irr, ih (Module.finrank ℂ (Q.restrictScalars ℂ)) hdimQ_lt ρQ rfl]
      have hF_split : F ρ = F ρS + F ρQ := (hF_iso eProd.symm).trans (hF_prod ρS ρQ)
      rw [hF_split, Int.cast_add]

/-! ### Part 3: Lemma 2.1(3) (Regular Factorization) & Abstract Theorem 1.2 & Theorem 1.1 -/

/-- **Lemma 2.1(3):** Regular representation factorization for every cyclic `H ≤ S.G`:
`S.ordL_intermediate ⊥ trivial = ∑ χ : H →* ℂˣ, S.ordL_intermediate H (charRep χ)`. -/
theorem lemma_2_1_regular_product_proof (S : EquivariantGaloisBSDSystem)
    (H : Subgroup S.G) [Fintype H] [IsCyclic H] :
    S.ordL_intermediate ⊥ (Representation.trivial ℂ (⊥ : Subgroup S.G) ℂ) =
      ∑ χ : H →* ℂˣ, S.ordL_intermediate H (charRep χ) := by
  classical
  obtain ⟨L, hL⟩ := exists_linear_extension_on_classFunc S.ordLRep S.ordLRep_iso S.ordLRep_prod
  suffices hC : (S.ordL_intermediate ⊥ (Representation.trivial ℂ (⊥ : Subgroup S.G) ℂ) : ℂ) =
      (∑ χ : H →* ℂˣ, S.ordL_intermediate H (charRep χ) : ℤ) by
    exact_mod_cast hC
  rw [S.ordL_intermediate_eq_ind, ← hL]
  push_cast
  have hsum_eq : (∑ χ : H →* ℂˣ, (S.ordL_intermediate H (charRep χ) : ℂ)) =
      L (∑ χ : H →* ℂˣ,
        (⟨(Representation.ind H.subtype (charRep χ)).character,
          fun g h => Representation.char_conj _ g h⟩ : ClassFunc S.G)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun χ _ => ?_
    rw [S.ordL_intermediate_eq_ind, hL]
  rw [hsum_eq]
  congr 1
  ext g
  simp only [Submodule.coe_sum, Finset.sum_apply]
  change (Representation.ind (⊥ : Subgroup S.G).subtype
      (Representation.trivial ℂ (⊥ : Subgroup S.G) ℂ)).character g =
    ∑ χ : H →* ℂˣ, (Representation.ind H.subtype (charRep χ)).character g
  rw [ind_character_eq (⊥ : Subgroup S.G), Finset.sum_congr rfl (fun χ _ => by
    rw [ind_character_eq H (charRep χ)])]
  unfold indChar
  have htriv_char : ∀ a : (⊥ : Subgroup S.G),
      (Representation.trivial ℂ (⊥ : Subgroup S.G) ℂ).character a = 1 := fun a => by
    unfold Representation.character Representation.trivial
    simp
  have hcardBot : (Fintype.card (⊥ : Subgroup S.G) : ℂ) = 1 := by
    have : Fintype.card (⊥ : Subgroup S.G) = 1 := Fintype.card_unique
    exact_mod_cast this
  rw [hcardBot, inv_one, one_mul]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hinner : ∀ y : S.G,
      (∑ χ : H →* ℂˣ,
        if h : y * g * y⁻¹ ∈ H then (charRep χ).character ⟨y * g * y⁻¹, h⟩ else 0) =
      if y * g * y⁻¹ = 1 then (Fintype.card H : ℂ) else 0 := by
    intro y
    by_cases hmem : y * g * y⁻¹ ∈ H
    · simp only [hmem, ↓reduceDIte]
      have hch : ∀ χ : H →* ℂˣ, (charRep χ).character ⟨y * g * y⁻¹, hmem⟩ =
          (χ ⟨y * g * y⁻¹, hmem⟩ : ℂ) := fun χ => by
        unfold Representation.character charRep; simp
      simp_rw [hch]
      rw [sum_cyclic_chars (H := H) ⟨y * g * y⁻¹, hmem⟩]
      by_cases h1 : y * g * y⁻¹ = 1
      · simp [h1]
      · have hsub1 : (⟨y * g * y⁻¹, hmem⟩ : H) ≠ 1 := fun h => h1 (congr_arg Subtype.val h)
        simp [h1, hsub1]
    · have hne1 : y * g * y⁻¹ ≠ 1 := fun h => hmem (h ▸ H.one_mem)
      simp [hmem, hne1]
  simp_rw [hinner]
  have hcardH : (Fintype.card H : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := H)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h1 : y * g * y⁻¹ = 1
  · simp only [h1, Subgroup.one_mem, ↓reduceDIte, ↓reduceIte, htriv_char, inv_mul_cancel₀ hcardH]
  · have hmem : y * g * y⁻¹ ∉ (⊥ : Subgroup S.G) := by
      rw [Subgroup.mem_bot]; exact h1
    simp [h1, hmem]

/-- Combined proof of `lemma_2_1_primitive_completions`. -/
theorem lemma_2_1_proof :
    (∀ d : FunctionalEqOrderData, d.rChi = d.rConj) ∧
    (∀ d : FunctionalEqOrderData, Even (d.rChi + d.rConj)) ∧
    (∀ (S : EquivariantGaloisBSDSystem) (H : Subgroup S.G) [Fintype H] [IsCyclic H],
      S.ordL_intermediate ⊥ (Representation.trivial ℂ (⊥ : Subgroup S.G) ℂ) =
        ∑ χ : H →* ℂˣ, S.ordL_intermediate H (charRep χ)) :=
  ⟨functionalEq_rChi_eq_rConj, functionalEq_even_sum,
   fun S H _ _ => lemma_2_1_regular_product_proof S H⟩

/-- Combined proof of `prop_2_4_analytic_upper_bound`. -/
theorem prop_2_4_proof :
    (∀ (m : ℕ) (rY : ℤ), UpperComparisonProfileData m rY → SatisfiesUpperGainBound m rY) ∧
    (∀ (m : ℕ) (rY : ℤ), SatisfiesUpperGainBound m rY → (m : ℤ) ≤ rY) ∧
    (∀ (S : EquivariantGaloisBSDSystem),
      (Module.finrank ℚ S.MWQ : ℤ) ≤
        S.ordL_intermediate ⊥ (Representation.trivial ℂ (⊥ : Subgroup S.G) ℂ)) :=
  ⟨upperGain_of_profile, upperGain_limit_le,
   fun S => upperGain_limit_le _ _ (upperGain_of_profile _ _ S.upper_P)⟩

/-- Helper: complexification preserves `finrank`: `finrank ℂ (ℂ ⊗[ℚ] MWQ) = finrank ℚ MWQ`. -/
private lemma finrank_complexify (MWQ : Type*) [AddCommGroup MWQ] [Module ℚ MWQ]
    [FiniteDimensional ℚ MWQ] :
    Module.finrank ℂ (ℂ ⊗[ℚ] MWQ) = Module.finrank ℚ MWQ := by
  let b := Module.finBasis ℚ MWQ
  let bC : Module.Basis (Fin (Module.finrank ℚ MWQ)) ℂ (ℂ ⊗[ℚ] MWQ) :=
    Algebra.TensorProduct.basis ℂ b
  rw [Module.finrank_eq_card_basis bC, Fintype.card_fin]

/-- Helper: `complexifyRep (mwRepQ.comp H.subtype) = (complexifyRep mwRepQ).comp H.subtype`. -/
private lemma complexifyRep_comp {G : Type*} [Group G] (H : Subgroup G)
    {MWQ : Type*} [AddCommGroup MWQ] [Module ℚ MWQ]
    (mwRepQ : Representation ℚ G MWQ) :
    complexifyRep (mwRepQ.comp H.subtype) = (complexifyRep mwRepQ).comp H.subtype := by
  rfl

/-- **Abstract Theorem 1.2 (base field `F`):** End-to-end proof wiring Prop 2.4, Lemma 2.1,
Prop 3.1, Prop 4.3, cyclic squeeze, and cyclic-induced class-function span. -/
theorem abstract_equivariant_rank_eq_proof (S : EquivariantGaloisBSDSystem)
    {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ S.G W) :
    S.ordLRep ρ = (homDim ρ (complexifyRep S.mwRepQ) : ℤ) := by
  classical
  have hcyclic_eq : ∀ (H : Subgroup S.G) [Fintype H] [IsCyclic H] (χ : H →* ℂˣ),
      S.ordL_intermediate H (charRep χ) =
        (homDim (charRep χ) ((complexifyRep S.mwRepQ).comp H.subtype) : ℤ) := by
    intro H _ _
    let rNat : (H →* ℂˣ) → ℕ := fun χ => (S.ordL_intermediate H (charRep χ)).toNat
    let mNat : (H →* ℂˣ) → ℕ := fun χ => homDim (charRep χ) ((complexifyRep S.mwRepQ).comp H.subtype)
    have hnn : ∀ χ : H →* ℂˣ, 0 ≤ S.ordL_intermediate H (charRep χ) := fun χ => by
      rw [S.ordL_intermediate_eq_ind]; exact S.ordLRep_nonneg _
    have hle : ∀ χ : H →* ℂˣ, rNat χ ≤ mNat χ := by
      intro χ
      by_cases hpos : 0 < S.ordL_intermediate H (charRep χ)
      · by_cases hreal : IsRealChar χ
        · let inp := S.cyclicRealInput H χ hreal hpos
          obtain ⟨dir⟩ := prop_3_1_field_directions_proof.1 (rNat χ) inp.dirSpace
          let real := inp.pointsFromAxes dir
          have hmem : ∀ i, real.X i ∈ real.mwSub := fun i =>
            real.hdesc_mem i
              (prop_4_3_descent_proof.2 (real.descentX i)).2.2
              (prop_4_3_descent_proof.2 (real.descentY i)).2.2
          have hlb := (prop_4_3_lower_bounds_proof.2.1 (real.rel hmem)).2
          rw [inp.twist_rk_eq, complexifyRep_comp] at hlb
          exact hlb
        · let inp := S.cyclicNonrealInput H χ hreal hpos
          obtain ⟨dir⟩ := prop_3_1_char_directions_proof χ (rNat χ) inp.dirSpace
          let real := inp.pointsFromAxes dir
          have hmem : ∀ i a, real.X i a ∈ real.mwSub := fun i a =>
            real.hdesc_mem i a
              (prop_4_3_descent_proof.2 (real.descentX i a)).2.2
              (prop_4_3_descent_proof.2 (real.descentY i a)).2.2
          have heq : ∀ i a, real.X i a = real.galAct a (real.X i 1) := by
            have hf := prop_4_3_equivariance_proof real.frob
            rw [real.hfrob_X] at hf
            exact hf
          have hlb := prop_4_3_lower_bounds_proof.2.2 (real.rel hmem heq)
          rw [complexifyRep_comp] at hlb
          exact hlb
      · have h0 : S.ordL_intermediate H (charRep χ) = 0 := le_antisymm (not_lt.mp hpos) (hnn χ)
        simp [rNat, h0]
    have hsum_m : ∑ χ : H →* ℂˣ, mNat χ = Module.finrank ℚ S.MWQ := by
      have : Invertible (Nat.card H : ℂ) := invertibleOfNonzero (by
        rw [Nat.card_eq_fintype_card]; exact_mod_cast Fintype.card_ne_zero (α := H))
      have hcardH : (Fintype.card H : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := H)
      have hC : (∑ χ : H →* ℂˣ, (mNat χ : ℂ)) = (Module.finrank ℚ S.MWQ : ℂ) := by
        let ρH : Representation ℂ H (ℂ ⊗[ℚ] S.MWQ) := (complexifyRep S.mwRepQ).comp H.subtype
        have hterm : ∀ χ : H →* ℂˣ, (mNat χ : ℂ) =
            (Nat.card H : ℂ)⁻¹ * ∑ g : H, ρH.character g * (χ g⁻¹ : ℂ) := fun χ => by
          unfold mNat homDim
          rw [← Representation.card_inv_mul_sum_char_mul_char_eq_finrank (charRep χ) ρH]
          congr 1; refine Finset.sum_congr rfl fun g _ => ?_
          rw [charRep_character]
        simp_rw [hterm]
        rw [← Finset.mul_sum, Finset.sum_comm]
        have hinner : ∀ g : H,
            (∑ χ : H →* ℂˣ, ρH.character g * (χ g⁻¹ : ℂ)) =
            ρH.character g * (if g⁻¹ = 1 then (Fintype.card H : ℂ) else 0) := fun g => by
          rw [← Finset.mul_sum, sum_cyclic_chars (H := H) g⁻¹]
        simp_rw [hinner]
        rw [Finset.sum_eq_single (1 : H)]
        · simp only [inv_one, ↓reduceIte, Representation.char_one, Nat.card_eq_fintype_card]
          rw [finrank_complexify]
          field_simp [hcardH]
        · intro g _ hg
          have hgi : g⁻¹ ≠ 1 := by simpa using hg
          simp [hgi]
        · intro hm; exact absurd (Finset.mem_univ 1) hm
      exact_mod_cast hC
    have hsum_r : ((∑ χ : H →* ℂˣ, rNat χ : ℕ) : ℤ) =
        S.ordL_intermediate ⊥ (Representation.trivial ℂ (⊥ : Subgroup S.G) ℂ) := by
      rw [lemma_2_1_regular_product_proof S H]
      push_cast
      refine Finset.sum_congr rfl fun χ _ => ?_
      exact Int.toNat_of_nonneg (hnn χ)
    have hupper : (Module.finrank ℚ S.MWQ : ℤ) ≤
        S.ordL_intermediate ⊥ (Representation.trivial ℂ (⊥ : Subgroup S.G) ℂ) :=
      prop_2_4_proof.2.2 S
    have hsum_le : ∑ χ : H →* ℂˣ, mNat χ ≤ ∑ χ : H →* ℂˣ, rNat χ := by
      have hZ : ((∑ χ : H →* ℂˣ, mNat χ : ℕ) : ℤ) ≤ ((∑ χ : H →* ℂˣ, rNat χ : ℕ) : ℤ) := by
        rw [hsum_m, hsum_r]; exact hupper
      exact_mod_cast hZ
    intro χ
    have hsq := cyclic_squeeze_eq_proof mNat rNat hle hsum_le χ
    have hr_eq : (rNat χ : ℤ) = S.ordL_intermediate H (charRep χ) := Int.toNat_of_nonneg (hnn χ)
    rw [← hr_eq, ← hsq]
  obtain ⟨L_ord, hL_ord⟩ := exists_linear_extension_on_classFunc S.ordLRep S.ordLRep_iso S.ordLRep_prod
  let V := complexifyRep S.mwRepQ
  have hhom_iso : ∀ {W₁ W₂ : Type} [AddCommGroup W₁] [Module ℂ W₁] [FiniteDimensional ℂ W₁]
      [AddCommGroup W₂] [Module ℂ W₂] [FiniteDimensional ℂ W₂]
      {ρ₁ : Representation ℂ S.G W₁} {ρ₂ : Representation ℂ S.G W₂},
      ρ₁.Equiv ρ₂ → (homDim ρ₁ V : ℤ) = (homDim ρ₂ V : ℤ) := by
    intro W₁ W₂ _ _ _ _ _ _ ρ₁ ρ₂ e
    have : Invertible (Nat.card S.G : ℂ) := invertibleOfNonzero (by
      rw [Nat.card_eq_fintype_card]; exact_mod_cast Fintype.card_ne_zero (α := S.G))
    have h1 := Representation.card_inv_mul_sum_char_mul_char_eq_finrank ρ₁ V
    have h2 := Representation.card_inv_mul_sum_char_mul_char_eq_finrank ρ₂ V
    rw [Representation.char_iso e] at h1
    have hC : (homDim ρ₁ V : ℂ) = (homDim ρ₂ V : ℂ) := by
      unfold homDim; rw [← h1, h2]
    have hN : homDim ρ₁ V = homDim ρ₂ V := by exact_mod_cast hC
    exact_mod_cast hN
  have hhom_prod : ∀ {W₁ W₂ : Type} [AddCommGroup W₁] [Module ℂ W₁] [FiniteDimensional ℂ W₁]
      [AddCommGroup W₂] [Module ℂ W₂] [FiniteDimensional ℂ W₂]
      (ρ₁ : Representation ℂ S.G W₁) (ρ₂ : Representation ℂ S.G W₂),
      (homDim (ρ₁.prod ρ₂) V : ℤ) = (homDim ρ₁ V : ℤ) + (homDim ρ₂ V : ℤ) := by
    intro W₁ W₂ _ _ _ _ _ _ ρ₁ ρ₂
    have : Invertible (Nat.card S.G : ℂ) := invertibleOfNonzero (by
      rw [Nat.card_eq_fintype_card]; exact_mod_cast Fintype.card_ne_zero (α := S.G))
    have h1 := Representation.card_inv_mul_sum_char_mul_char_eq_finrank (ρ₁.prod ρ₂) V
    have h2 := Representation.card_inv_mul_sum_char_mul_char_eq_finrank ρ₁ V
    have h3 := Representation.card_inv_mul_sum_char_mul_char_eq_finrank ρ₂ V
    have hch : ∀ g : S.G, (ρ₁.prod ρ₂).character g = ρ₁.character g + ρ₂.character g := fun g => by
      unfold Representation.character; exact LinearMap.trace_prodMap' (ρ₁ g) (ρ₂ g)
    have hC : (homDim (ρ₁.prod ρ₂) V : ℂ) = (homDim ρ₁ V : ℂ) + (homDim ρ₂ V : ℂ) := by
      unfold homDim
      rw [← h1, ← h2, ← h3]
      simp_rw [hch, mul_add, Finset.sum_add_distrib, mul_add]
    have hN : homDim (ρ₁.prod ρ₂) V = homDim ρ₁ V + homDim ρ₂ V := by exact_mod_cast hC
    exact_mod_cast hN
  obtain ⟨L_hom, hL_hom⟩ := exists_linear_extension_on_classFunc
    (fun {_} _ _ _ σ => (homDim σ V : ℤ)) hhom_iso hhom_prod
  let Δ : ClassFunc S.G →ₗ[ℂ] ℂ := L_ord - L_hom
  have hΔ_zero : Δ = 0 := by
    refine (cyclic_induced_spans_class_functions_proof S.G).2.2 Δ ?_
    intro H _ _ _ χ
    have hcf : indCharClassFunc H (fun h : H => (χ h : ℂ)) =
        ⟨(Representation.ind H.subtype (charRep χ)).character,
          fun g h => Representation.char_conj _ g h⟩ := by
      ext g
      change indChar H (fun h : H => (χ h : ℂ)) g =
        (Representation.ind H.subtype (charRep χ)).character g
      rw [ind_character_eq H (charRep χ)]
      congr 1; funext h; unfold Representation.character charRep; simp
    rw [hcf]
    change L_ord _ - L_hom _ = 0
    rw [hL_ord, hL_hom, ← S.ordL_intermediate_eq_ind H (charRep χ), hcyclic_eq H χ,
      frobenius_reciprocity_homDim H (charRep χ) V]
    simp only [Int.cast_natCast]
    exact sub_self _
  have hΔρ : Δ ⟨ρ.character, fun g h => Representation.char_conj ρ g h⟩ = 0 := by
    rw [hΔ_zero]; rfl
  change L_ord _ - L_hom _ = 0 at hΔρ
  rw [hL_ord, hL_hom] at hΔρ
  have hC : (S.ordLRep ρ : ℂ) = (homDim ρ V : ℂ) := sub_eq_zero.mp hΔρ
  exact_mod_cast hC

/-- **Abstract Theorem 1.2 (intermediate subgroup `A ≤ G`):** via `ind` + Frobenius reciprocity. -/
theorem abstract_equivariant_intermediate_eq_proof (S : EquivariantGaloisBSDSystem)
    (A : Subgroup S.G)
    {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ A W) :
    S.ordL_intermediate A ρ =
      (homDim ρ ((complexifyRep S.mwRepQ).comp A.subtype) : ℤ) := by
  rw [S.ordL_intermediate_eq_ind A ρ, abstract_equivariant_rank_eq_proof S _,
    frobenius_reciprocity_homDim A ρ (complexifyRep S.mwRepQ)]

/-- **Abstract Theorem 1.1:** covers all 3 CM branches + `r = 0` + trivial-tower non-CM. -/
theorem abstract_cm_bsd_rank_eq_proof (S : CMCurveFieldSystem) :
    S.ordL = (S.rk : ℤ) := by
  cases S with
  | cmCurve d =>
    change d.ordL = (Module.finrank ℚ d.MWQ : ℤ)
    have hupper : (Module.finrank ℚ d.MWQ : ℤ) ≤ d.ordL :=
      upperGain_limit_le _ _ (upperGain_of_profile _ _ d.upper_F)
    by_cases hpos : 0 < d.ordL
    · have hlb : d.ordL.toNat ≤ Module.finrank ℚ d.MWQ := by
        cases hbr : d.branch hpos with
        | nonsplit sp p =>
          obtain ⟨dir⟩ := prop_3_1_field_directions_proof.1 d.ordL.toNat sp
          let real := p dir
          have hmem : ∀ i, real.X i ∈ real.mwSub := fun i =>
            real.hdesc_mem i
              (prop_4_3_descent_proof.2 (real.descentX i)).2.2
              (prop_4_3_descent_proof.2 (real.descentY i)).2.2
          exact (prop_4_3_lower_bounds_proof.2.1 (real.rel hmem)).2
        | splitCommon _ _ sp p =>
          obtain ⟨dir⟩ := prop_3_1_field_directions_proof.2.1 d.ordL.toNat sp
          let real := p dir
          have hmem : ∀ i, real.X i ∈ real.mwSub := fun i =>
            real.hdesc_mem i
              (prop_4_3_descent_proof.2 (real.descentX i)).2.2
              (prop_4_3_descent_proof.2 (real.descentY i)).2.2
          exact (prop_4_3_lower_bounds_proof.2.1 (real.rel hmem)).2
        | splitMatrix _ _ sp p =>
          obtain ⟨dir⟩ := prop_3_1_field_directions_proof.2.2 d.ordL.toNat sp
          let real := p dir
          have hmem : ∀ i, real.X i ∈ real.mwSub := fun i =>
            real.hdesc_mem i
              (prop_4_3_descent_proof.2 (real.descentX i)).2.2
              (prop_4_3_descent_proof.2 (real.descentY i)).2.2
          exact (prop_4_3_lower_bounds_proof.2.1 (real.rel hmem)).2
      have hlbZ : d.ordL ≤ (Module.finrank ℚ d.MWQ : ℤ) := by
        have h1 : (d.ordL.toNat : ℤ) = d.ordL := Int.toNat_of_nonneg d.hordL_nonneg
        omega
      exact le_antisymm hlbZ hupper
    · have h0 : d.ordL = 0 := le_antisymm (not_lt.mp hpos) d.hordL_nonneg
      omega
  | nonCMCurve sys hTriv =>
    change sys.ordLRep (Representation.trivial ℂ sys.G ℂ) = (Module.finrank ℚ sys.MWQ : ℤ)
    rw [abstract_equivariant_rank_eq_proof sys (Representation.trivial ℂ sys.G ℂ)]
    have : Invertible (Nat.card sys.G : ℂ) := invertibleOfNonzero (by
      rw [Nat.card_eq_fintype_card]; exact_mod_cast Fintype.card_ne_zero (α := sys.G))
    have h1 := Representation.card_inv_mul_sum_char_mul_char_eq_finrank
      (Representation.trivial ℂ sys.G ℂ) (complexifyRep sys.mwRepQ)
    have hcard : Nat.card sys.G = 1 := Nat.card_unique
    rw [hcard, Nat.cast_one, inv_one, one_mul] at h1
    have hsum : (∑ g : sys.G, (complexifyRep sys.mwRepQ).character g *
        (Representation.trivial ℂ sys.G ℂ).character g⁻¹) =
        (Module.finrank ℚ sys.MWQ : ℂ) := by
      rw [Finset.sum_eq_single (1 : sys.G)]
      · rw [inv_one, Representation.char_one, Representation.char_one, finrank_complexify,
          Module.finrank_self, Nat.cast_one, mul_one]
      · intro g _ hg; exact absurd (Subsingleton.elim g 1) hg
      · intro hm; exact absurd (Finset.mem_univ 1) hm
    rw [hsum] at h1
    have hN : homDim (Representation.trivial ℂ sys.G ℂ) (complexifyRep sys.mwRepQ) =
        Module.finrank ℚ sys.MWQ := by
      unfold homDim; exact_mod_cast h1.symm
    exact_mod_cast hN

/-! ### Part 4: Concrete Arithmetic Theorems 1.1 & 1.2 (Derived from Entire Twisted L-Functions!) -/

/-- Helper: induced representations of trivial `ℂ`-reps from `A = ⊥` and `⊥` are isomorphic. -/
private noncomputable def indBotEquiv {G : Type} [Group G] (A : Subgroup G) (hA : A = ⊥)
    (ρ₁ : Representation ℂ A ℂ) (hρ₁ : ∀ a : A, ρ₁ a = LinearMap.id) :
    (Representation.ind A.subtype ρ₁).Equiv
      (Representation.ind (⊥ : Subgroup G).subtype (Representation.trivial ℂ (⊥ : Subgroup G) ℂ)) := by
  let ρ₂ : Representation ℂ (⊥ : Subgroup G) ℂ := Representation.trivial ℂ (⊥ : Subgroup G) ℂ
  let toL : Representation.IndV A.subtype ρ₁ →ₗ[ℂ]
      Representation.IndV (⊥ : Subgroup G).subtype ρ₂ :=
    Representation.Coinvariants.lift _
      (Representation.Coinvariants.mk _)
      (fun a => by
        have ha1 : (a : G) = 1 := Subgroup.mem_bot.mp (hA ▸ a.2)
        apply TensorProduct.ext'
        intro m w
        have hlr : Representation.leftRegular ℂ G (a : G) m = m := by
          rw [ha1, map_one]; rfl
        change Representation.Coinvariants.mk _ (Representation.leftRegular ℂ G (a : G) m ⊗ₜ[ℂ] ρ₁ a w) =
          Representation.Coinvariants.mk _ (m ⊗ₜ[ℂ] w)
        rw [hlr, hρ₁ a, LinearMap.id_apply])
  let invL : Representation.IndV (⊥ : Subgroup G).subtype ρ₂ →ₗ[ℂ]
      Representation.IndV A.subtype ρ₁ :=
    Representation.Coinvariants.lift _
      (Representation.Coinvariants.mk _)
      (fun a => by
        have ha1 : (a : G) = 1 := Subgroup.mem_bot.mp a.2
        apply TensorProduct.ext'
        intro m w
        have hlr : Representation.leftRegular ℂ G (a : G) m = m := by
          rw [ha1, map_one]; rfl
        change Representation.Coinvariants.mk _ (Representation.leftRegular ℂ G (a : G) m ⊗ₜ[ℂ] w) =
          Representation.Coinvariants.mk _ (m ⊗ₜ[ℂ] w)
        rw [hlr])
  let eLin : Representation.IndV A.subtype ρ₁ ≃ₗ[ℂ]
      Representation.IndV (⊥ : Subgroup G).subtype ρ₂ :=
    LinearEquiv.ofLinearMap toL invL
      (Representation.IndV.hom_ext _ _ fun _ => by apply LinearMap.ext; intro _; rfl)
      (Representation.IndV.hom_ext _ _ fun _ => by apply LinearMap.ext; intro _; rfl)
  exact Representation.Equiv.mk eLin fun x =>
    Representation.IndV.hom_ext _ _ fun g => by
      apply LinearMap.ext; intro w
      change toL (Representation.ind A.subtype ρ₁ x (Representation.IndV.mk A.subtype ρ₁ g w)) =
        Representation.ind (⊥ : Subgroup G).subtype ρ₂ x
          (toL (Representation.IndV.mk A.subtype ρ₁ g w))
      rw [Representation.ind_mk]
      change Representation.IndV.mk _ _ (g * x⁻¹) w =
        Representation.ind _ _ x (Representation.IndV.mk _ _ g w)
      rw [Representation.ind_mk]

/-- Build the `EquivariantGaloisBSDSystem` from concrete `ArithmeticEquivariantInputs`,
**PROVING** `ordLRep_iso`, `ordLRep_prod`, `ordLRep_nonneg`, and `ordL_intermediate_eq_ind`
directly from the entire twisted analytic functions via `hasOrderAtOne_unique` and
`hasOrderAtOne_mul`! -/
private noncomputable def toAbstractEquivariantSystem
    {F P : Type} [Field F] [NumberField F] [DecidableEq F]
    [Field P] [NumberField P] [DecidableEq P]
    [Algebra F P] [IsGalois F P]
    {hF : IsTotallyRealOrCM F}
    {R : IntermediateField F P} {hR : IsTotallyRealOrCM R}
    {hR_gal : IsGalois F R}
    {hPR_ab : ∀ x ∈ R.fixingSubgroup, ∀ y ∈ R.fixingSubgroup, x * y = y * x}
    {E : WeierstrassCurve F} [E.IsElliptic]
    {hNonCM : ¬ HasGeometricCM E}
    [FiniteDimensional ℚ (MordellWeilQ (E.baseChange P))]
    (H : ArithmeticEquivariantInputs F P hF R hR hR_gal hPR_ab E hNonCM) :
    EquivariantGaloisBSDSystem where
  G := P ≃ₐ[F] P
  N := R.fixingSubgroup
  hN_normal := by
    have : Normal F R := hR_gal.to_normal
    refine ⟨fun σ hσ τ => ?_⟩
    rintro ⟨x, hx⟩
    have hcomm := AlgEquiv.restrictNormal_commutes τ⁻¹ R ⟨x, hx⟩
    have hτinv : τ⁻¹ x ∈ R := by
      change (algebraMap R P) (τ⁻¹.restrictNormal R ⟨x, hx⟩) = τ⁻¹ x at hcomm
      rw [← hcomm]
      exact (τ⁻¹.restrictNormal R ⟨x, hx⟩).2
    have hfix : σ (τ⁻¹ x) = τ⁻¹ x := hσ ⟨τ⁻¹ x, hτinv⟩
    change τ (σ (τ⁻¹ x)) = x
    rw [hfix]
    exact AlgEquiv.apply_symm_apply τ x
  hN_abelian := hPR_ab
  MWQ := MordellWeilQ (E.baseChange P)
  mwRepQ := mwGaloisRep (P := P) E
  ordLRep := fun {_} _ _ _ ρ => H.ordLRep ρ
  ordL_intermediate := fun A {_} _ _ _ ρ => H.ordLRep (Representation.ind A.subtype ρ)
  ordLRep_iso := fun {_ _ _ _ _ _ _ _ ρ₁ ρ₂} e => by
    have hL := H.Lcont_rep_iso e
    have h1 := (H.hLcont_rep ρ₁).1
    have h2 := (H.hLcont_rep ρ₂).1
    rw [hL] at h1
    exact hasOrderAtOne_unique h1 h2
  ordLRep_prod := fun {_ _ _ _ _ _ _ _} ρ₁ ρ₂ => by
    have hprod_fn : H.Lcont_rep (ρ₁.prod ρ₂) = fun s => H.Lcont_rep ρ₁ s * H.Lcont_rep ρ₂ s :=
      funext (H.Lcont_rep_prod ρ₁ ρ₂)
    have h1 := (H.hLcont_rep (ρ₁.prod ρ₂)).1
    rw [hprod_fn] at h1
    exact hasOrderAtOne_unique h1 (hasOrderAtOne_mul (H.hLcont_rep ρ₁).1 (H.hLcont_rep ρ₂).1)
  ordL_intermediate_eq_ind := fun _ {_} _ _ _ _ => rfl
  ordLRep_nonneg := fun {_} _ _ _ ρ => (H.hLcont_rep ρ).1.2.1
  upper_P := by
    have htop_eq :
        H.ordL_intermediate ⊤ (Representation.trivial ℂ (P ≃ₐ[(⊤ : IntermediateField F P)] P) ℂ) =
        H.ordLRep (Representation.ind (⊥ : Subgroup (P ≃ₐ[F] P)).subtype
          (Representation.trivial ℂ (⊥ : Subgroup (P ≃ₐ[F] P)) ℂ)) := by
      have hfn1 : H.Lcont_intermediate_rep ⊤
          (Representation.trivial ℂ (P ≃ₐ[(⊤ : IntermediateField F P)] P) ℂ) =
          H.Lcont_rep (Representation.ind (⊤ : IntermediateField F P).fixingSubgroup.subtype
            ((Representation.trivial ℂ (P ≃ₐ[(⊤ : IntermediateField F P)] P) ℂ).comp
              (⊤ : IntermediateField F P).fixingSubgroupEquiv.toMonoidHom)) :=
        funext (H.Lcont_intermediate_eq_ind ⊤ _)
      have hord1 : H.ordL_intermediate ⊤
          (Representation.trivial ℂ (P ≃ₐ[(⊤ : IntermediateField F P)] P) ℂ) =
          H.ordLRep (Representation.ind (⊤ : IntermediateField F P).fixingSubgroup.subtype
            ((Representation.trivial ℂ (P ≃ₐ[(⊤ : IntermediateField F P)] P) ℂ).comp
              (⊤ : IntermediateField F P).fixingSubgroupEquiv.toMonoidHom)) := by
        have ha := (H.hLcont_intermediate_rep ⊤
          (Representation.trivial ℂ (P ≃ₐ[(⊤ : IntermediateField F P)] P) ℂ)).1
        rw [hfn1] at ha
        exact hasOrderAtOne_unique ha (H.hLcont_rep _).1
      rw [hord1]
      let ρ_top := Representation.ind (⊤ : IntermediateField F P).fixingSubgroup.subtype
        ((Representation.trivial ℂ (P ≃ₐ[(⊤ : IntermediateField F P)] P) ℂ).comp
          (⊤ : IntermediateField F P).fixingSubgroupEquiv.toMonoidHom)
      let ρ_bot := Representation.ind (⊥ : Subgroup (P ≃ₐ[F] P)).subtype
        (Representation.trivial ℂ (⊥ : Subgroup (P ≃ₐ[F] P)) ℂ)
      let e := indBotEquiv (⊤ : IntermediateField F P).fixingSubgroup
        IntermediateField.fixingSubgroup_top
        ((Representation.trivial ℂ (P ≃ₐ[(⊤ : IntermediateField F P)] P) ℂ).comp
          (⊤ : IntermediateField F P).fixingSubgroupEquiv.toMonoidHom)
        (fun _ => rfl)
      have hL := H.Lcont_rep_iso e
      have h1 := (H.hLcont_rep ρ_top).1
      rw [hL] at h1
      exact hasOrderAtOne_unique h1 (H.hLcont_rep ρ_bot).1
    exact htop_eq ▸ H.upper_P
  cyclicRealInput := fun K _ _ χ hreal hpos => H.cyclicRealInput K χ hreal hpos
  cyclicNonrealInput := fun K _ _ χ hnreal hpos => H.cyclicNonrealInput K χ hnreal hpos

/-- **Concrete Theorem 1.2 (`thm:eq`, base field `F`)**. -/
theorem theorem_1_2_equivariant_rank_proof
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
  abstract_equivariant_rank_eq_proof (toAbstractEquivariantSystem H) ρ

/-- **Concrete Theorem 1.2 (`thm:eq`, every intermediate field `Y` of `P/F`)**. -/
theorem theorem_1_2_intermediate_field_proof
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
        ((complexifyRep (mwGaloisRep (P := P) E)).comp Y.fixingSubgroup.subtype) : ℤ) := by
  have hfn : H.Lcont_intermediate_rep Y ρ =
      H.Lcont_rep (Representation.ind Y.fixingSubgroup.subtype
        (ρ.comp Y.fixingSubgroupEquiv.toMonoidHom)) :=
    funext (H.Lcont_intermediate_eq_ind Y ρ)
  have hord : H.ordL_intermediate Y ρ =
      H.ordLRep (Representation.ind Y.fixingSubgroup.subtype
        (ρ.comp Y.fixingSubgroupEquiv.toMonoidHom)) := by
    have h1 := (H.hLcont_intermediate_rep Y ρ).1
    rw [hfn] at h1
    exact hasOrderAtOne_unique h1 (H.hLcont_rep _).1
  rw [hord]
  let S := toAbstractEquivariantSystem H
  let A : Subgroup S.G := Y.fixingSubgroup
  exact abstract_equivariant_intermediate_eq_proof S A
    (ρ.comp Y.fixingSubgroupEquiv.toMonoidHom)

/-- **Concrete Theorem 1.1 (`thm:cm`):** Birch and Swinnerton-Dyer rank equality over CM fields. -/
theorem theorem_1_1_bsd_rank_cm_field_proof
    {F : Type} [Field F] [NumberField F] [DecidableEq F] (hCM : IsCMField F)
    (E : WeierstrassCurve F) [E.IsElliptic]
    [FiniteDimensional ℚ (MordellWeilQ E)]
    [FiniteDimensional ℚ (MordellWeilQ (E.baseChange F))]
    (H : ArithmeticCMInputs F hCM E) :
    H.ordL_E = (mordellWeilRank E : ℤ) := by
  by_cases hE_cm : HasGeometricCM E
  · rcases H.cmCase hE_cm with ⟨hup, hbr⟩
    let d : CMCurveData :=
      { MWQ := MordellWeilQ E
        ordL := H.ordL_E
        hordL_nonneg := H.hLcont_E.1.2.1
        upper_F := hup
        branch := hbr }
    exact abstract_cm_bsd_rank_eq_proof (CMCurveFieldSystem.cmCurve d)
  · rcases H.nonCMCase hE_cm with ⟨Heq, htriv⟩
    let S := toAbstractEquivariantSystem Heq
    have hsub : Subsingleton S.G := (inferInstance : Subsingleton (F ≃ₐ[F] F))
    have hres := abstract_cm_bsd_rank_eq_proof (CMCurveFieldSystem.nonCMCurve S hsub)
    change Heq.ordLRep (Representation.trivial ℂ (F ≃ₐ[F] F) ℂ) =
      (mordellWeilRank (E.baseChange F) : ℤ) at hres
    rw [htriv] at hres
    have hbc : E.baseChange F = E := by
      change E.map (RingHom.id F) = E
      exact WeierstrassCurve.map_id E
    have hrk : mordellWeilRank (E.baseChange F) = mordellWeilRank E := by
      have hcongr : ∀ (E₁ E₂ : WeierstrassCurve F) [E₁.IsElliptic] [E₂.IsElliptic],
          E₁ = E₂ → mordellWeilRank E₁ = mordellWeilRank E₂ := by
        rintro E₁ _ _ _ rfl; rfl
      exact hcongr (E.baseChange F) E hbc
    rw [hrk] at hres
    exact hres

open Classical in
/-- Concrete two-coordinate descent bridge: combining `prop_4_3_descent_proof` for BOTH actual
coordinate degrees `e_x = [P(x):P]` and `e_y = [P(y):P]` with `point_descends_of_coord_degree_one`
directly yields a genuine `P`-rational point `ptP : (E.baseChange P).toAffine.Point`. -/
theorem concrete_point_descent_from_two_coord_counts_proof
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
        (IsScalarTower.toAlgHom F P (AlgebraicClosure P)) ptP = pt := by
  refine point_descends_of_coord_degree_one E pt ?_
  cases pt with
  | zero => trivial
  | some x y h =>
    rcases hcounts with ⟨dx, dy, hdx, hdy⟩
    have hex : dx.e = 1 := (prop_4_3_descent_proof.2 dx).2.2
    have hey : dy.e = 1 := (prop_4_3_descent_proof.2 dy).2.2
    exact ⟨hdx.symm.trans hex, hdy.symm.trans hey⟩

end BSDRankCM
