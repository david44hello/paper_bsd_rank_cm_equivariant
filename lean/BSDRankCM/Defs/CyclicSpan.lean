-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.RepresentationTheory.Character
public import Mathlib.RepresentationTheory.Induced
public import Mathlib.RepresentationTheory.Intertwining
public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.RepresentationTheory.Maschke
public import Mathlib.RepresentationTheory.Semisimple
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.RootsOfUnity.Complex

@[expose] public section

namespace BSDRankCM

open scoped BigOperators TensorProduct

/-- Complex class functions on a group `G`: functions `G → ℂ` constant on conjugacy classes. -/
def ClassFunc (G : Type*) [Group G] : Submodule ℂ (G → ℂ) where
  carrier := { f : G → ℂ | ∀ g h : G, f (h * g * h⁻¹) = f g }
  zero_mem' _ _ := rfl
  add_mem' hf₁ hf₂ g h := by simp [hf₁ g h, hf₂ g h]
  smul_mem' c f hf g h := by simp [hf g h]

/-- Standard normalized Hermitian inner product on functions `G → ℂ`:
`⟨f₁, f₂⟩_G = |G|⁻¹ ∑_{g ∈ G} conj(f₁ g) * f₂ g`. -/
noncomputable def classInner {G : Type*} [Group G] [Fintype G] (f₁ f₂ : G → ℂ) : ℂ :=
  ((Fintype.card G : ℂ))⁻¹ * ∑ g : G, star (f₁ g) * f₂ g

/-- Classical induced class function `Ind_H^G ψ` for a subgroup `H ≤ G`:
`(Ind_H^G ψ)(g) = |H|⁻¹ ∑_{x ∈ G, x g x⁻¹ ∈ H} ψ(x g x⁻¹)`. -/
noncomputable def indChar {G : Type*} [Group G] [Fintype G]
    (H : Subgroup G) [Fintype H] [DecidablePred (· ∈ H)]
    (ψ : H → ℂ) (g : G) : ℂ :=
  ((Fintype.card H : ℂ))⁻¹ *
    ∑ x : G, if hx : x * g * x⁻¹ ∈ H then ψ ⟨x * g * x⁻¹, hx⟩ else 0

/-- `indChar H ψ` is always a class function on `G`. -/
noncomputable def indCharClassFunc {G : Type*} [Group G] [Fintype G]
    (H : Subgroup G) [Fintype H] [DecidablePred (· ∈ H)]
    (ψ : H → ℂ) : ClassFunc G :=
  ⟨indChar H ψ, by
    intro g h
    unfold indChar
    congr 1
    refine Fintype.sum_equiv (Equiv.mulRight h) _ _ fun x => ?_
    simp [mul_assoc]⟩

/-- One-dimensional complex representation associated to a character `χ : H →* ℂˣ`. -/
def charRep {H : Type*} [Group H] (χ : H →* ℂˣ) : Representation ℂ H ℂ where
  toFun h := (χ h : ℂ) • LinearMap.id
  map_one' := by ext; simp
  map_mul' a b := by ext; simp [mul_comm]

/-- Complexification `ℂ ⊗_ℚ V` of a rational representation `ρ : Representation ℚ G V`. -/
noncomputable def complexifyRep {G V : Type*} [Group G] [AddCommGroup V] [Module ℚ V]
    (ρ : Representation ℚ G V) : Representation ℂ G (ℂ ⊗[ℚ] V) where
  toFun g := LinearMap.baseChange ℂ (ρ g)
  map_one' := by
    ext x
    simp
  map_mul' g₁ g₂ := by
    ext x
    simp

/-- Multiplicity `dim_ℂ Hom_G(ρ, V)` of a complex representation `ρ` in `V`. -/
noncomputable def homDim {G W V : Type*} [Group G]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G W) (σ : Representation ℂ G V) : ℕ :=
  Module.finrank ℂ (Representation.IntertwiningMap ρ σ)

/-- Conjugation (dual) of a one-dimensional character `χ : H →* ℂˣ`. -/
noncomputable def conjChar {H : Type*} [Group H] (χ : H →* ℂˣ) : H →* ℂˣ :=
  χ⁻¹

/-- A character `χ : H →* ℂˣ` is real iff `χ^2 = 1` (equivalently `χ = χ⁻¹`). -/
def IsRealChar {H : Type*} [Group H] (χ : H →* ℂˣ) : Prop :=
  χ * χ = 1

/-- Finite-dimensionality of the induced representation `Representation.IndV φ ρ`. -/
instance instFiniteDimensionalIndV {G H A : Type*} [Group G] [Group H] [Fintype H]
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    (φ : G →* H) (ρ : Representation ℂ G A) :
    FiniteDimensional ℂ (Representation.IndV φ ρ) := by
  have : FiniteDimensional ℂ (MonoidAlgebra ℂ H) :=
    Module.Finite.of_basis (MonoidAlgebra.basis H ℂ)
  have : FiniteDimensional ℂ (TensorProduct ℂ (MonoidAlgebra ℂ H) A) := inferInstance
  exact Module.Finite.of_surjective
    (Representation.Coinvariants.mk
      (Representation.tprod ((Representation.leftRegular ℂ H).comp φ) ρ))
    (Submodule.mkQ_surjective _)

/-- Complexification of a finite-dimensional rational vector space is finite-dimensional over `ℂ`. -/
instance instFiniteDimensionalComplexify {V : Type*} [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] : FiniteDimensional ℂ (ℂ ⊗[ℚ] V) :=
  Module.Finite.of_basis ((Module.finBasis ℚ V).baseChange ℂ)

/-- Finiteness of the character group `H →* ℂˣ` for a finite group `H`: every value `χ h` lies
in the finite group `rootsOfUnity (Fintype.card H) ℂ`. -/
noncomputable instance instFintypeDualChar (H : Type*) [Group H] [Fintype H] :
    Fintype (H →* ℂˣ) := by
  classical
  have hpos : 0 < Fintype.card H := Fintype.card_pos_iff.mpr ⟨1⟩
  let n : ℕ+ := ⟨Fintype.card H, hpos⟩
  let f : (H →* ℂˣ) → (H → rootsOfUnity n ℂ) := fun χ h =>
    ⟨χ h, by
      rw [mem_rootsOfUnity]
      change (χ h) ^ Fintype.card H = 1
      rw [← map_pow, pow_card_eq_one, map_one]⟩
  have hf : Function.Injective f := by
    intro χ₁ χ₂ hEq
    ext h
    have hval : (χ₁ h : ℂˣ) = (χ₂ h : ℂˣ) := congr_arg Subtype.val (congr_fun hEq h)
    exact congr_arg Units.val hval
  have : Finite (H →* ℂˣ) := Finite.of_injective f hf
  exact Fintype.ofFinite (H →* ℂˣ)

/-- The subspace of `ClassFunc G` spanned over `ℂ` by all cyclic-induced characters
`Ind_H^G χ` (`H ≤ G` cyclic, `χ : H →* ℂˣ`). -/
noncomputable def cyclicInducedSpan (G : Type*) [Group G] [Fintype G] :
    Submodule ℂ (ClassFunc G) := by
  classical
  exact Submodule.span ℂ
    { f : ClassFunc G |
      ∃ (H : Subgroup G) (_ : IsCyclic H) (χ : H →* ℂˣ),
        f = indCharClassFunc H (fun h => (χ h : ℂ)) }

end BSDRankCM
