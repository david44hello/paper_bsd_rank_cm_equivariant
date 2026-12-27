-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BSDRankCM.Defs.DirectionAlgebra
public import BSDRankCM.Proofs.CyclicSpan
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.GroupTheory.Index
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

namespace BSDRankCM

open scoped BigOperators RealInnerProductSpace

/-! ### Helper: Character Sum Over Any Finite Abelian Group (via Maschke on `leftRegular`) -/

/-- Character of `charRep χ` is `fun h => (χ h : ℂ)`. -/
lemma charRep_character {H : Type*} [Group H] (χ : H →* ℂˣ) (h : H) :
    (charRep χ).character h = (χ h : ℂ) := by
  simp [Representation.character, charRep]

/-- Any `1`-dimensional representation `ρ : Representation ℂ H V` on `V` with `finrank ℂ V = 1`
is isomorphic to `charRep χ` for a unique `χ : H →* ℂˣ`. -/
lemma exists_charRep_equiv_of_finrank_one {H V : Type*} [Group H]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ H V) (h1 : Module.finrank ℂ V = 1) :
    ∃ χ : H →* ℂˣ, Nonempty (ρ.Equiv (charRep χ)) := by
  let b : Module.Basis (Fin 1) ℂ V := Module.finBasisOfFinrankEq ℂ V h1
  let e : V ≃ₗ[ℂ] ℂ := b.equivFun.trans (LinearEquiv.funUnique (Fin 1) ℂ ℂ)
  let c : H → ℂ := fun h => e (ρ h (e.symm 1))
  have hc_one : c 1 = 1 := by simp [c]
  have hc_mul : ∀ a b : H, c (a * b) = c a * c b := by
    intro a b
    have hsmul : ∀ (h : H) (v : V), e (ρ h v) = c h * e v := by
      intro h v
      have hv : v = e v • e.symm 1 := by
        apply e.injective
        simp
      conv_lhs => rw [hv, map_smul, map_smul]
      simp [c, smul_eq_mul, mul_comm]
    simp only [c, map_mul, Module.End.mul_apply]
    rw [hsmul a, hsmul b, e.apply_symm_apply, mul_one]
  have hc_ne : ∀ h : H, c h ≠ 0 := by
    intro h h0
    have h1' : (1 : ℂ) = 0 := by
      calc (1 : ℂ) = c 1 := hc_one.symm
        _ = c (h * h⁻¹) := by rw [mul_inv_cancel]
        _ = c h * c h⁻¹ := hc_mul h h⁻¹
        _ = 0 := by rw [h0, zero_mul]
    exact one_ne_zero h1'
  let χ : H →* ℂˣ :=
    { toFun := fun h => Units.mk0 (c h) (hc_ne h)
      map_one' := Units.ext hc_one
      map_mul' := fun a b => Units.ext (hc_mul a b) }
  refine ⟨χ, ⟨Representation.Equiv.mk e fun h => ?_⟩⟩
  ext v
  have hv : v = e v • e.symm 1 := by apply e.injective; simp
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, charRep, MonoidHom.coe_mk, OneHom.coe_mk,
    LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
  conv_lhs => rw [hv, map_smul, map_smul]
  simp [c, χ, mul_comm]

/-- Character of `Representation.leftRegular ℂ H` is `|H|` at `1` and `0` elsewhere. -/
lemma leftRegular_character {H : Type*} [Group H] [Fintype H] [DecidableEq H] (h : H) :
    (Representation.leftRegular ℂ H).character h = if h = 1 then (Fintype.card H : ℂ) else 0 := by
  unfold Representation.character
  let b := MonoidAlgebra.basis H ℂ
  rw [LinearMap.trace_eq_matrix_trace ℂ b]
  simp only [Matrix.trace, Matrix.diag_apply]
  have hdiag : ∀ x : H,
      LinearMap.toMatrix b b (Representation.leftRegular ℂ H h) x x = if h = 1 then 1 else 0 := by
    intro x
    rw [LinearMap.toMatrix_apply]
    have hbx : b x = MonoidAlgebra.single x (1 : ℂ) := by simp [b, MonoidAlgebra.basis]
    have hact : (Representation.leftRegular ℂ H h) (b x) = b (h * x) := by
      rw [hbx]
      simp [b, MonoidAlgebra.basis, Representation.leftRegular]
    rw [hact, b.repr_self, Finsupp.single_apply]
    have hiff : h * x = x ↔ h = 1 := by
      constructor
      · intro hx; exact mul_right_cancel (hx.trans (one_mul x).symm)
      · rintro rfl; exact one_mul x
    simp [hiff]
  simp_rw [hdiag]
  split_ifs with hh
  · simp
  · simp

/-- Decomposition of any finite-dimensional complex representation of a finite abelian group
into a sum of characters `χ : H →* ℂˣ`, counted by `homDim (charRep χ) ρ`. -/
lemma abelian_character_decomp {H V : Type*} [CommGroup H] [Fintype H]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ H V) :
    ∀ h : H, ρ.character h = ∑ χ : H →* ℂˣ, (homDim (charRep χ) ρ : ℂ) * (χ h : ℂ) := by
  classical
  have : Invertible (Nat.card H : ℂ) := invertibleOfNonzero (by
    rw [Nat.card_eq_fintype_card]; exact_mod_cast Fintype.card_ne_zero (α := H))
  suffices ∀ n : ℕ, ∀ {W : Type _} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
      (σ : Representation ℂ H W), Module.finrank ℂ W = n →
      ∀ h : H, σ.character h = ∑ χ : H →* ℂˣ, (homDim (charRep χ) σ : ℂ) * (χ h : ℂ) by
    exact this (Module.finrank ℂ V) ρ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W _ _ _ σ hdim h
    by_cases hn0 : n = 0
    · subst hn0
      have : Subsingleton W := Module.finrank_zero_iff.mp hdim
      have hchar0 : σ.character h = 0 := by
        unfold Representation.character
        have htr : σ h = 0 := Subsingleton.elim _ _
        rw [htr, map_zero]
      have hhom0 : ∀ χ : H →* ℂˣ, homDim (charRep χ) σ = 0 := fun χ => by
        unfold homDim
        have : Subsingleton (Representation.IntertwiningMap (charRep χ) σ) :=
          ⟨fun f g => by ext; exact Subsingleton.elim _ _⟩
        exact Module.finrank_zero_of_subsingleton
      simp [hchar0, hhom0]
    · have hpos : 0 < Module.finrank ℂ W := by omega
      have hNW : Nontrivial W := Module.nontrivial_of_finrank_pos hpos
      have hNmod : Nontrivial σ.asModule :=
        (Representation.asModuleEquiv σ).symm.injective.nontrivial
      have hex_min : ∃ S : Submodule (MonoidAlgebra ℂ H) σ.asModule,
          S ≠ ⊥ ∧ ∀ T : Submodule (MonoidAlgebra ℂ H) σ.asModule, T ≤ S → T = ⊥ ∨ T = S := by
        let P : ℕ → Prop := fun k =>
          ∃ S : Submodule (MonoidAlgebra ℂ H) σ.asModule,
            S ≠ ⊥ ∧ Module.finrank ℂ (S.restrictScalars ℂ) = k
        have hP : ∃ k, P k := ⟨Module.finrank ℂ W, ⊤, top_ne_bot, by
          have e : ((⊤ : Submodule (MonoidAlgebra ℂ H) σ.asModule).restrictScalars ℂ) ≃ₗ[ℂ] W :=
            (Submodule.topEquiv (R := ℂ) (M := σ.asModule)).trans
              (Representation.asModuleEquiv σ)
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
            Submodule.eq_of_le_of_finrank_eq hTS (le_antisymm hTdim_le (by omega))
          exact Submodule.ext fun x => SetLike.ext_iff.mp hEqR x
      obtain ⟨S, hSne, hSmin⟩ := hex_min
      have hNS : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr hSne
      have hSsimple : IsSimpleModule (MonoidAlgebra ℂ H) S :=
        { exists_pair_ne := ⟨⊥, ⊤, bot_ne_top⟩
          eq_bot_or_eq_top := fun T => by
            have hmap := hSmin (T.map S.subtype) (Submodule.map_subtype_le S T)
            rcases hmap with hbot | htop
            · left
              rw [Submodule.eq_bot_iff]
              intro x hx
              have hx0 : (x : σ.asModule) = 0 := by
                have hmem : (x : σ.asModule) ∈ T.map S.subtype := ⟨x, hx, rfl⟩
                rw [hbot] at hmem; exact hmem
              exact Subtype.ext hx0
            · right
              exact eq_top_iff.mpr fun x _ => by
                have hx : (x : σ.asModule) ∈ T.map S.subtype := htop.symm ▸ x.2
                rcases hx with ⟨y, hyT, hyx⟩
                have : y = x := Subtype.ext hyx
                exact this ▸ hyT }
      have hSS : IsSemisimpleModule (MonoidAlgebra ℂ H) σ.asModule :=
        (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule σ).mp inferInstance
      obtain ⟨Q, hSQ⟩ := ComplementedLattice.exists_isCompl S
      let ρS : Representation ℂ H (S.restrictScalars ℂ) :=
        { toFun := fun g =>
            { toFun := fun x => ⟨(MonoidAlgebra.single g (1 : ℂ)) • x.1, Submodule.smul_mem S _ x.2⟩
              map_add' := fun _ _ => Subtype.ext (smul_add _ _ _)
              map_smul' := fun c x => Subtype.ext (by
                change (MonoidAlgebra.single g (1 : ℂ)) • (c • x.1) =
                  c • ((MonoidAlgebra.single g (1 : ℂ)) • x.1)
                exact (smul_comm c (MonoidAlgebra.single g (1 : ℂ)) x.1).symm) }
          map_one' := by
            ext x
            change (MonoidAlgebra.single (1 : H) (1 : ℂ)) • x.1 = x.1
            exact one_smul (MonoidAlgebra ℂ H) x.1
          map_mul' := fun g₁ g₂ => by
            ext x
            change (MonoidAlgebra.single (g₁ * g₂) (1 : ℂ)) • x.1 =
              (MonoidAlgebra.single g₁ (1 : ℂ)) • ((MonoidAlgebra.single g₂ (1 : ℂ)) • x.1)
            rw [smul_smul, MonoidAlgebra.single_mul_single, one_mul] }
      let ρQ : Representation ℂ H (Q.restrictScalars ℂ) :=
        { toFun := fun g =>
            { toFun := fun x => ⟨(MonoidAlgebra.single g (1 : ℂ)) • x.1, Submodule.smul_mem Q _ x.2⟩
              map_add' := fun _ _ => Subtype.ext (smul_add _ _ _)
              map_smul' := fun c x => Subtype.ext (by
                change (MonoidAlgebra.single g (1 : ℂ)) • (c • x.1) =
                  c • ((MonoidAlgebra.single g (1 : ℂ)) • x.1)
                exact (smul_comm c (MonoidAlgebra.single g (1 : ℂ)) x.1).symm) }
          map_one' := by
            ext x
            change (MonoidAlgebra.single (1 : H) (1 : ℂ)) • x.1 = x.1
            exact one_smul (MonoidAlgebra ℂ H) x.1
          map_mul' := fun g₁ g₂ => by
            ext x
            change (MonoidAlgebra.single (g₁ * g₂) (1 : ℂ)) • x.1 =
              (MonoidAlgebra.single g₁ (1 : ℂ)) • ((MonoidAlgebra.single g₂ (1 : ℂ)) • x.1)
            rw [smul_smul, MonoidAlgebra.single_mul_single, one_mul] }
      have : FiniteDimensional ℂ σ.asModule :=
        Module.Finite.equiv (Representation.asModuleEquiv σ).symm
      have : FiniteDimensional ℂ (S.restrictScalars ℂ) := inferInstance
      have : FiniteDimensional ℂ (Q.restrictScalars ℂ) := inferInstance
      let eSmod : ρS.asModule ≃ₗ[MonoidAlgebra ℂ H] S :=
        { toFun := fun x => Representation.asModuleEquiv ρS x
          map_add' := fun _ _ => map_add (Representation.asModuleEquiv ρS) _ _
          map_smul' := fun m x => by
            refine MonoidAlgebra.induction_on
              (motive := fun m => Representation.asModuleEquiv ρS (m • x) =
                m • Representation.asModuleEquiv ρS x) m ?_ ?_ ?_
            · intro g
              rw [MonoidAlgebra.of_apply, Representation.asModuleEquiv_map_smul,
                Representation.asAlgebraHom_single, one_smul]
              rfl
            · intro a b ha hb
              simp only [add_smul, map_add, ha, hb]
            · intro c a ha
              change Representation.asModuleEquiv ρS ((c • a) • x) =
                (c • a) • Representation.asModuleEquiv ρS x
              rw [smul_assoc, smul_assoc, map_smul, ha]
          invFun := fun x => (Representation.asModuleEquiv ρS).symm x
          left_inv := fun x => (Representation.asModuleEquiv ρS).symm_apply_apply x
          right_inv := fun x => (Representation.asModuleEquiv ρS).apply_symm_apply x }
      have hSmod_nontriv : Nontrivial ρS.asModule := eSmod.symm.injective.nontrivial
      have hSmod_simple : IsSimpleModule (MonoidAlgebra ℂ H) ρS.asModule :=
        { exists_pair_ne := ⟨⊥, ⊤, bot_ne_top⟩
          eq_bot_or_eq_top := fun T => by
            rcases hSsimple.eq_bot_or_eq_top (T.map eSmod.toLinearMap) with hbot | htop
            · left
              rw [Submodule.eq_bot_iff]
              intro x hx
              have : eSmod x = 0 := by
                have hmem : eSmod x ∈ T.map eSmod.toLinearMap := ⟨x, hx, rfl⟩
                rw [hbot] at hmem; exact hmem
              exact eSmod.injective (this.trans (map_zero eSmod).symm)
            · right
              rw [eq_top_iff]
              intro x _
              have hmem : eSmod x ∈ T.map eSmod.toLinearMap := htop.symm ▸ Submodule.mem_top
              rcases hmem with ⟨y, hyT, hyx⟩
              exact (eSmod.injective hyx) ▸ hyT }
      have hρS_irr : ρS.IsIrreducible :=
        (Representation.irreducible_iff_isSimpleModule_asModule ρS).mpr hSmod_simple
      have hdimS : Module.finrank ℂ (S.restrictScalars ℂ) = 1 :=
        Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative (ρ := ρS)
      obtain ⟨χ₀, ⟨eS⟩⟩ := exists_charRep_equiv_of_finrank_one ρS hdimS
      let eProdM : (S × Q) ≃ₗ[MonoidAlgebra ℂ H] σ.asModule :=
        Submodule.prodEquivOfIsCompl S Q hSQ
      let eProdLin : (S.restrictScalars ℂ × Q.restrictScalars ℂ) ≃ₗ[ℂ] W :=
        { toFun := fun p => Representation.asModuleEquiv σ (eProdM (p.1, p.2))
          map_add' := fun p₁ p₂ => by
            let a : S × Q := (p₁.1, p₁.2)
            let b : S × Q := (p₂.1, p₂.2)
            change Representation.asModuleEquiv σ (eProdM (a + b)) =
              Representation.asModuleEquiv σ (eProdM a) +
              Representation.asModuleEquiv σ (eProdM b)
            rw [map_add, map_add]
          map_smul' := fun c p => by
            let a : S × Q := (p.1, p.2)
            change Representation.asModuleEquiv σ (eProdM (c • a)) =
              c • Representation.asModuleEquiv σ (eProdM a)
            have h1 : eProdM (c • a) = c • eProdM a := by
              rw [← algebraMap_smul (MonoidAlgebra ℂ H) c a,
                ← algebraMap_smul (MonoidAlgebra ℂ H) c (eProdM a), eProdM.map_smul]
            rw [h1, map_smul]
          invFun := fun w =>
            let pq := eProdM.symm ((Representation.asModuleEquiv σ).symm w)
            (pq.1, pq.2)
          left_inv := fun p => by
            have h1 : eProdM.symm ((Representation.asModuleEquiv σ).symm
                (Representation.asModuleEquiv σ (eProdM (p.1, p.2)))) = (p.1, p.2) := by
              rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
              rfl
            exact Prod.ext (congr_arg Prod.fst h1) (congr_arg Prod.snd h1)
          right_inv := fun w => by simp }
      let eProd : (ρS.prod ρQ).Equiv σ :=
        Representation.Equiv.mk eProdLin fun g => by
          apply LinearMap.ext
          rintro ⟨⟨s, hs⟩, ⟨q, hq⟩⟩
          change Representation.asModuleEquiv σ (eProdM (MonoidAlgebra.single g (1 : ℂ) • (⟨s, hs⟩ : S),
            MonoidAlgebra.single g (1 : ℂ) • (⟨q, hq⟩ : Q))) =
            σ g (Representation.asModuleEquiv σ (eProdM ((⟨s, hs⟩ : S), (⟨q, hq⟩ : Q))))
          rw [← Prod.smul_mk, eProdM.map_smul, Representation.asModuleEquiv_map_smul,
            Representation.asAlgebraHom_single, one_smul]
      have hdim_sum : Module.finrank ℂ (S.restrictScalars ℂ) +
          Module.finrank ℂ (Q.restrictScalars ℂ) = n := by
        rw [← hdim, ← eProd.toLinearEquiv.finrank_eq, Module.finrank_prod]
      have hdimQ_lt : Module.finrank ℂ (Q.restrictScalars ℂ) < n := by omega
      have hchar_split : σ.character h = (χ₀ h : ℂ) + ρQ.character h := by
        rw [← Representation.char_iso eProd]
        have hprod_char : (ρS.prod ρQ).character h = ρS.character h + ρQ.character h := by
          unfold Representation.character
          exact LinearMap.trace_prodMap' (ρS h) (ρQ h)
        rw [hprod_char, Representation.char_iso eS, charRep_character]
      have hhom_split : ∀ χ : H →* ℂˣ,
          (homDim (charRep χ) σ : ℂ) =
            (if χ = χ₀ then (1 : ℂ) else 0) + (homDim (charRep χ) ρQ : ℂ) := by
        intro χ
        have hchar_all : ∀ g : H, σ.character g = (χ₀ g : ℂ) + ρQ.character g := fun g => by
          rw [← Representation.char_iso eProd]
          have hprod_char : (ρS.prod ρQ).character g = ρS.character g + ρQ.character g := by
            unfold Representation.character
            exact LinearMap.trace_prodMap' (ρS g) (ρQ g)
          rw [hprod_char, Representation.char_iso eS, charRep_character]
        have h1 : (homDim (charRep χ) σ : ℂ) =
            (Nat.card H : ℂ)⁻¹ * ∑ g : H, σ.character g * (charRep χ).character g⁻¹ := by
          unfold homDim
          exact (Representation.card_inv_mul_sum_char_mul_char_eq_finrank (charRep χ) σ).symm
        have h2 : (homDim (charRep χ) ρQ : ℂ) =
            (Nat.card H : ℂ)⁻¹ * ∑ g : H, ρQ.character g * (charRep χ).character g⁻¹ := by
          unfold homDim
          exact (Representation.card_inv_mul_sum_char_mul_char_eq_finrank (charRep χ) ρQ).symm
        have heqS : (Nat.card H : ℂ)⁻¹ * ∑ g : H, (χ₀ g : ℂ) * (χ g⁻¹ : ℂ) =
            if χ = χ₀ then 1 else 0 := by
          by_cases hχ : χ = χ₀
          · simp only [hχ, ↓reduceIte]
            have hterm : ∀ g : H, (χ₀ g : ℂ) * (χ₀ g⁻¹ : ℂ) = 1 := fun g => by
              rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
            simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
            rw [Nat.card_eq_fintype_card]
            have hne : (Fintype.card H : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := H)
            exact inv_mul_cancel₀ hne
          · simp only [hχ, ↓reduceIte]
            have hex : ∃ a : H, (χ₀ a : ℂ) * (χ a⁻¹ : ℂ) ≠ 1 := by
              by_contra hall
              push Not at hall
              apply hχ
              refine MonoidHom.ext fun a => Units.ext ?_
              have ha := hall a
              have hmul : (χ₀ a : ℂ) = (χ a : ℂ) := by
                calc (χ₀ a : ℂ) = ((χ₀ a : ℂ) * (χ a⁻¹ : ℂ)) * (χ a : ℂ) := by
                      rw [mul_assoc, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one,
                        Units.val_one, mul_one]
                  _ = 1 * (χ a : ℂ) := by rw [ha]
                  _ = (χ a : ℂ) := one_mul _
              exact hmul.symm
            obtain ⟨a, ha⟩ := hex
            set Ssum := ∑ g : H, (χ₀ g : ℂ) * (χ g⁻¹ : ℂ)
            have hshift : ((χ₀ a : ℂ) * (χ a⁻¹ : ℂ)) * Ssum = Ssum := by
              rw [Finset.mul_sum]
              refine Fintype.sum_equiv (Equiv.mulLeft a) _ _ fun g => ?_
              change ((χ₀ a : ℂ) * (χ a⁻¹ : ℂ)) * ((χ₀ g : ℂ) * (χ g⁻¹ : ℂ)) =
                (χ₀ (a * g) : ℂ) * (χ (a * g)⁻¹ : ℂ)
              simp only [map_mul, mul_inv_rev, Units.val_mul]
              ring
            have hS0 : Ssum = 0 := by
              have : ((χ₀ a : ℂ) * (χ a⁻¹ : ℂ) - 1) * Ssum = 0 := by linear_combination hshift
              exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr ha)
            change (Nat.card H : ℂ)⁻¹ * Ssum = 0
            rw [hS0, mul_zero]
        rw [h1, h2]
        simp_rw [hchar_all, add_mul, Finset.sum_add_distrib, mul_add, charRep_character]
        rw [heqS]
      rw [hchar_split, ih (Module.finrank ℂ Q) hdimQ_lt ρQ rfl h]
      simp_rw [hhom_split, add_mul, Finset.sum_add_distrib]
      congr 1
      simp

/-- Character orthogonality for ANY finite abelian group `H`:
`∑ ψ : H →* ℂˣ, (ψ h : ℂ) = if h = 1 then |H| else 0`. -/
theorem sum_abelian_chars {H : Type*} [CommGroup H] [Fintype H] [DecidableEq H] (h : H) :
    ∑ ψ : H →* ℂˣ, (ψ h : ℂ) = if h = 1 then (Fintype.card H : ℂ) else 0 := by
  have : Invertible (Nat.card H : ℂ) := invertibleOfNonzero (by
    rw [Nat.card_eq_fintype_card]; exact_mod_cast Fintype.card_ne_zero (α := H))
  have hreg := abelian_character_decomp (Representation.leftRegular ℂ H) h
  rw [leftRegular_character] at hreg
  have hmult : ∀ ψ : H →* ℂˣ, (homDim (charRep ψ) (Representation.leftRegular ℂ H) : ℂ) = 1 := by
    intro ψ
    unfold homDim
    rw [← Representation.card_inv_mul_sum_char_mul_char_eq_finrank]
    simp_rw [leftRegular_character, charRep_character]
    rw [Finset.sum_eq_single (1 : H)]
    · simp only [↓reduceIte, inv_one, map_one, Units.val_one, mul_one, Nat.card_eq_fintype_card]
      have hne : (Fintype.card H : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := H)
      exact inv_mul_cancel₀ hne
    · intro x _ hx; simp [hx]
    · intro h1; exact absurd (Finset.mem_univ 1) h1
  simp_rw [hmult, one_mul] at hreg
  exact hreg.symm

/-! ### Section 3.1: Scaled Extension & Finite Fourier Energy -/

theorem scaled_ext_and_fourier_energy_proof :
    (∀ {K : Type} [Group K] [Fintype K] (U : Subgroup K) [DecidablePred (· ∈ U)]
      (f g : U → ℝ),
      finConv (scaledExt U f) (scaledExt U g) = scaledExt U (finConv f g) ∧
      finInvol (scaledExt U f) = scaledExt U (finInvol f) ∧
      ∀ u : U, rightTrans (u : K) (scaledExt U f) = scaledExt U (rightTrans u f)) ∧
    (∀ {H : Type} [CommGroup H] [Fintype H] (q : H → Quaternion ℝ) (g : H),
      ∑ a : H, quatInner (q a) (q (a * g)) =
        ((Fintype.card H : ℝ))⁻¹ *
          ∑ ψ : H →* ℂˣ, ((ψ g : ℂ).re) * c4NormSq (quatFourier q ψ)) := by
  constructor
  · intro K _ _ U _ f g
    refine ⟨?_, ?_, ?_⟩
    · ext x
      unfold finConv scaledExt
      by_cases hx : x ∈ U
      · simp only [hx, ↓reduceDIte]
        have hsub :
            (∑ y : K, (if hy : y ∈ U then (U.index : ℝ) * f ⟨y, hy⟩ else 0) *
                (if hyx : y⁻¹ * x ∈ U then (U.index : ℝ) * g ⟨y⁻¹ * x, hyx⟩ else 0)) =
              ∑ y ∈ Finset.univ.filter (· ∈ U),
                (if hy : y ∈ U then (U.index : ℝ) * f ⟨y, hy⟩ else 0) *
                  (if hyx : y⁻¹ * x ∈ U then (U.index : ℝ) * g ⟨y⁻¹ * x, hyx⟩ else 0) := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun y _ hy => ?_
          have hnot : y ∉ U := fun hU => hy (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hU⟩)
          simp [hnot]
        rw [hsub]
        have hbij :
            (∑ y ∈ Finset.univ.filter (· ∈ U),
              (if hy : y ∈ U then (U.index : ℝ) * f ⟨y, hy⟩ else 0) *
                (if hyx : y⁻¹ * x ∈ U then (U.index : ℝ) * g ⟨y⁻¹ * x, hyx⟩ else 0)) =
              (U.index : ℝ) * (U.index : ℝ) * ∑ u : U, f u * g (u⁻¹ * ⟨x, hx⟩) := by
          rw [Finset.mul_sum]
          symm
          refine Finset.sum_bij (fun u _ => (u : K)) ?_ ?_ ?_ ?_
          · intro u _; simp [u.2]
          · intro u₁ _ u₂ _ h; exact Subtype.ext h
          · intro y hy
            have hyU : y ∈ U := (Finset.mem_filter.mp hy).2
            exact ⟨⟨y, hyU⟩, Finset.mem_univ _, rfl⟩
          · intro u _
            have hux : (u : K)⁻¹ * x ∈ U := U.mul_mem (U.inv_mem u.2) hx
            have hsub_eq : (u⁻¹ * ⟨x, hx⟩ : U) = ⟨(u : K)⁻¹ * x, hux⟩ := Subtype.ext rfl
            simp only [u.2, hux, ↓reduceDIte, hsub_eq]
            ring
        rw [hbij]
        have hlag : (Fintype.card K : ℝ) = (Fintype.card U : ℝ) * (U.index : ℝ) := by
          have hnat : Fintype.card U * U.index = Fintype.card K := by
            rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
            exact Subgroup.card_mul_index U
          exact_mod_cast hnat.symm
        have hUne : (Fintype.card U : ℝ) ≠ 0 := by
          exact_mod_cast Fintype.card_pos_iff.mpr ⟨(1 : U)⟩ |>.ne'
        have hind_ne : (U.index : ℝ) ≠ 0 := by
          have hKpos : (0 : ℝ) < (Fintype.card K : ℝ) := by
            exact_mod_cast Fintype.card_pos_iff.mpr ⟨(1 : K)⟩
          intro h0; rw [h0, mul_zero] at hlag; linarith
        rw [hlag]
        field_simp [hUne, hind_ne]
      · simp only [hx, ↓reduceDIte]
        have hzero : ∀ y : K,
            (if hy : y ∈ U then (U.index : ℝ) * f ⟨y, hy⟩ else 0) *
              (if hyx : y⁻¹ * x ∈ U then (U.index : ℝ) * g ⟨y⁻¹ * x, hyx⟩ else 0) = 0 := by
          intro y
          by_cases hy : y ∈ U
          · have hyx : y⁻¹ * x ∉ U := fun h => hx (by
              have := U.mul_mem hy h
              simpa [mul_assoc] using this)
            simp [hy, hyx]
          · simp [hy]
        simp [hzero]
    · ext x
      unfold finInvol scaledExt
      by_cases hx : x ∈ U
      · have hxi : x⁻¹ ∈ U := U.inv_mem hx
        have hsub : (⟨x, hx⟩⁻¹ : U) = ⟨x⁻¹, hxi⟩ := Subtype.ext rfl
        simp [hx, hxi, hsub]
      · have hxi : x⁻¹ ∉ U := fun h => hx (by simpa using U.inv_mem h)
        simp [hx, hxi]
    · intro u
      ext x
      unfold rightTrans scaledExt
      by_cases hx : x ∈ U
      · have hxu : x * (u : K)⁻¹ ∈ U := U.mul_mem hx (U.inv_mem u.2)
        have hsub : (⟨x, hx⟩ * u⁻¹ : U) = ⟨x * (u : K)⁻¹, hxu⟩ := Subtype.ext rfl
        simp [hx, hxu, hsub]
      · have hxu : x * (u : K)⁻¹ ∉ U := fun h => hx (by
          have := U.mul_mem h u.2
          simpa [mul_assoc] using this)
        simp [hx, hxu]
  · intro H _ _ q g
    classical
    have hq_inner : ∀ z w : Quaternion ℝ,
        quatInner z w = ∑ i : Fin 4, quatCoords z i * quatCoords w i := by
      intro z w
      simp [quatInner, quatCoords, Fin.sum_univ_four]
    have hq_symm : ∀ z w : Quaternion ℝ, quatInner z w = quatInner w z := by
      intro z w; simp [hq_inner, mul_comm]
    have hnormSq_eq : ∀ ψ : H →* ℂˣ,
        (c4NormSq (quatFourier q ψ) : ℂ) =
          ∑ a : H, ∑ b : H, (ψ (a⁻¹ * b) : ℂ) * (quatInner (q a) (q b) : ℂ) := by
      intro ψ
      unfold c4NormSq quatFourier
      push_cast
      have hterm : ∀ i : Fin 4,
          ((‖∑ a : H, (ψ a : ℂ) * (quatCoords (q a) i : ℂ)‖ : ℂ) ^ 2) =
            ∑ a : H, ∑ b : H, (ψ (a⁻¹ * b) : ℂ) *
              ((quatCoords (q a) i : ℂ) * (quatCoords (q b) i : ℂ)) := by
        intro i
        rw [← Complex.conj_mul', map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [map_mul, Complex.conj_ofReal]
        have hst : starRingEnd ℂ (ψ a : ℂ) = (ψ a⁻¹ : ℂ) := char_star_eq_inv ψ a
        rw [hst, map_mul, Units.val_mul]
        ring
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.mul_sum, hq_inner]
      push_cast
      rfl
    have hre_psi : ∀ ψ : H →* ℂˣ, ((ψ g : ℂ).re : ℂ) = ((ψ g : ℂ) + (ψ g⁻¹ : ℂ)) / 2 := by
      intro ψ
      have hst : starRingEnd ℂ (ψ g : ℂ) = (ψ g⁻¹ : ℂ) := char_star_eq_inv ψ g
      rw [← hst]
      exact Complex.re_eq_add_conj (ψ g : ℂ)
    have hC : ((∑ a : H, quatInner (q a) (q (a * g)) : ℝ) : ℂ) =
        ((((Fintype.card H : ℝ))⁻¹ *
          ∑ ψ : H →* ℂˣ, ((ψ g : ℂ).re) * c4NormSq (quatFourier q ψ) : ℝ) : ℂ) := by
      push_cast
      simp_rw [hre_psi, hnormSq_eq]
      have hsum_calc :
          (∑ ψ : H →* ℂˣ, ((ψ g : ℂ) + (ψ g⁻¹ : ℂ)) / 2 *
              ∑ a : H, ∑ b : H, (ψ (a⁻¹ * b) : ℂ) * (quatInner (q a) (q b) : ℂ)) =
            (Fintype.card H : ℂ) * ∑ a : H, (quatInner (q a) (q (a * g)) : ℂ) := by
        have hlhs : ∀ ψ : H →* ℂˣ,
            ((ψ g : ℂ) + (ψ g⁻¹ : ℂ)) / 2 *
                ∑ a : H, ∑ b : H, (ψ (a⁻¹ * b) : ℂ) * (quatInner (q a) (q b) : ℂ) =
              (2 : ℂ)⁻¹ *
                ((∑ a : H, ∑ b : H, (quatInner (q a) (q b) : ℂ) * (ψ (g * (a⁻¹ * b)) : ℂ)) +
                 (∑ a : H, ∑ b : H, (quatInner (q a) (q b) : ℂ) * (ψ (g⁻¹ * (a⁻¹ * b)) : ℂ))) := by
          intro ψ
          rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          simp only [map_mul, Units.val_mul]
          ring
        have hsplit :
            (∑ ψ : H →* ℂˣ, ((ψ g : ℂ) + (ψ g⁻¹ : ℂ)) / 2 *
                ∑ a : H, ∑ b : H, (ψ (a⁻¹ * b) : ℂ) * (quatInner (q a) (q b) : ℂ)) =
              (2 : ℂ)⁻¹ *
                ((∑ a : H, ∑ b : H, (quatInner (q a) (q b) : ℂ) *
                    ∑ ψ : H →* ℂˣ, (ψ (g * (a⁻¹ * b)) : ℂ)) +
                 (∑ a : H, ∑ b : H, (quatInner (q a) (q b) : ℂ) *
                    ∑ ψ : H →* ℂˣ, (ψ (g⁻¹ * (a⁻¹ * b)) : ℂ))) := by
          simp_rw [hlhs, ← Finset.mul_sum, Finset.sum_add_distrib]
          congr 1
          congr 1
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => by rw [Finset.mul_sum]
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => by rw [Finset.mul_sum]
        rw [hsplit]
        simp_rw [sum_abelian_chars]
        have hs1 : (∑ a : H, ∑ b : H, (quatInner (q a) (q b) : ℂ) *
              (if g * (a⁻¹ * b) = 1 then (Fintype.card H : ℂ) else 0)) =
            (Fintype.card H : ℂ) * ∑ a : H, (quatInner (q a) (q (a * g⁻¹)) : ℂ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_eq_single (a * g⁻¹)]
          · simp [mul_comm]
          · intro b _ hb
            have hne : g * (a⁻¹ * b) ≠ 1 := by
              intro h1
              apply hb
              calc b = a * g⁻¹ * (g * (a⁻¹ * b)) := by group
                _ = a * g⁻¹ * 1 := by rw [h1]
                _ = a * g⁻¹ := mul_one _
            simp [hne]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        have hs2 : (∑ a : H, ∑ b : H, (quatInner (q a) (q b) : ℂ) *
              (if g⁻¹ * (a⁻¹ * b) = 1 then (Fintype.card H : ℂ) else 0)) =
            (Fintype.card H : ℂ) * ∑ a : H, (quatInner (q a) (q (a * g)) : ℂ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_eq_single (a * g)]
          · simp [mul_comm]
          · intro b _ hb
            have hne : g⁻¹ * (a⁻¹ * b) ≠ 1 := by
              intro h1
              apply hb
              calc b = a * g * (g⁻¹ * (a⁻¹ * b)) := by group
                _ = a * g * 1 := by rw [h1]
                _ = a * g := mul_one _
            simp [hne]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        have hreindex' : (∑ a : H, (quatInner (q a) (q (a * g⁻¹)) : ℂ)) =
            ∑ a : H, (quatInner (q a) (q (a * g)) : ℂ) := by
          refine Fintype.sum_equiv (Equiv.mulRight g⁻¹) _ _ fun a => ?_
          change (quatInner (q a) (q (a * g⁻¹)) : ℂ) =
            (quatInner (q (a * g⁻¹)) (q ((a * g⁻¹) * g)) : ℂ)
          have hinv : (a * g⁻¹) * g = a := by group
          rw [hinv, hq_symm]
        rw [hs1, hs2, hreindex']
        ring
      rw [hsum_calc]
      have hHne : (Fintype.card H : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := H)
      field_simp [hHne]
    exact_mod_cast hC

/-! ### Sections 3.2–3.3: Quaternion Matrix Embedding & Universe-Polymorphic Character Block -/

lemma nonreal_char_trig_sums {H : Type*} [Group H] [Fintype H]
    (χ : H →* ℂˣ) (h_nonreal : χ * χ ≠ 1) :
    (∑ a : H, (χ a : ℂ).re ^ 2 = (Fintype.card H : ℝ) / 2) ∧
    (∑ a : H, (χ a : ℂ).im ^ 2 = (Fintype.card H : ℝ) / 2) ∧
    (∑ a : H, (χ a : ℂ).re * (χ a : ℂ).im = 0) := by
  have hex : ∃ g : H, ((χ g : ℂ) ^ 2) ≠ 1 := by
    by_contra hall
    push Not at hall
    apply h_nonreal
    refine MonoidHom.ext fun g => Units.ext ?_
    simpa [sq] using hall g
  obtain ⟨g, hg⟩ := hex
  have hsum_sq0 : ∑ a : H, (χ a : ℂ) ^ 2 = 0 := by
    have hshift : (χ g : ℂ) ^ 2 * (∑ a : H, (χ a : ℂ) ^ 2) = ∑ a : H, (χ a : ℂ) ^ 2 := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun a => ?_
      change (χ g : ℂ) ^ 2 * (χ a : ℂ) ^ 2 = (χ (g * a) : ℂ) ^ 2
      simp only [map_mul, Units.val_mul]
      ring
    have : ((χ g : ℂ) ^ 2 - 1) * (∑ a : H, (χ a : ℂ) ^ 2) = 0 := by linear_combination hshift
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hg)
  have hre0 : ∑ a : H, ((χ a : ℂ).re ^ 2 - (χ a : ℂ).im ^ 2) = 0 := by
    have := congr_arg Complex.re hsum_sq0
    simp only [Complex.re_sum, Complex.zero_re, sq, Complex.mul_re] at this
    simpa [sq] using this
  have him0 : ∑ a : H, (2 * (χ a : ℂ).re * (χ a : ℂ).im) = 0 := by
    have := congr_arg Complex.im hsum_sq0
    simp only [Complex.im_sum, Complex.zero_im, sq, Complex.mul_im] at this
    convert this using 1
    refine Finset.sum_congr rfl fun a _ => by ring
  have hnorm1 : ∀ a : H, (χ a : ℂ).re ^ 2 + (χ a : ℂ).im ^ 2 = 1 := by
    intro a
    have hmul : star (χ a : ℂ) * (χ a : ℂ) = 1 := by
      rw [char_star_eq_inv, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]
    have hre := congr_arg Complex.re hmul
    simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.one_re] at hre
    linarith
  have hsum_add : ∑ a : H, ((χ a : ℂ).re ^ 2 + (χ a : ℂ).im ^ 2) = (Fintype.card H : ℝ) := by
    simp [hnorm1]
  have hsum_re : ∑ a : H, (χ a : ℂ).re ^ 2 = (Fintype.card H : ℝ) / 2 := by
    rw [Finset.sum_add_distrib] at hsum_add
    rw [Finset.sum_sub_distrib] at hre0
    linarith
  have hsum_im : ∑ a : H, (χ a : ℂ).im ^ 2 = (Fintype.card H : ℝ) / 2 := by
    rw [Finset.sum_add_distrib] at hsum_add
    linarith
  have hsum_cross : ∑ a : H, (χ a : ℂ).re * (χ a : ℂ).im = 0 := by
    have : 2 * ∑ a : H, (χ a : ℂ).re * (χ a : ℂ).im = 0 := by
      rw [Finset.mul_sum]
      convert him0 using 1
      refine Finset.sum_congr rfl fun a _ => by ring
    linarith
  exact ⟨hsum_re, hsum_im, hsum_cross⟩

lemma char_re_inv {H : Type*} [Group H] [Fintype H] (χ : H →* ℂˣ) (a : H) :
    (χ a⁻¹ : ℂ).re = (χ a : ℂ).re := by
  rw [← char_star_eq_inv]; simp

lemma char_im_inv {H : Type*} [Group H] [Fintype H] (χ : H →* ℂˣ) (a : H) :
    (χ a⁻¹ : ℂ).im = -(χ a : ℂ).im := by
  rw [← char_star_eq_inv]; simp

/-- Universe-polymorphic properties of `realCharProj` and `realCharStruct` for any nonreal
character `χ` (`χ² ≠ 1`) on any finite group `H` acting orthogonally on `W`. -/
lemma realCharProj_struct_props {H W : Type*} [Group H] [Fintype H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (actH : H →* (W →ₗ[ℝ] W))
    (horth : ∀ (a : H) (x y : W), ⟪actH a x, actH a y⟫ = ⟪x, y⟫)
    (χ : H →* ℂˣ) (h_nonreal : χ * χ ≠ 1) :
    let P := realCharProj (fun a => actH a) χ
    let S := realCharStruct (fun a => actH a) χ
    P.comp P = P ∧
    (∀ x y : W, ⟪P x, y⟫ = ⟪x, P y⟫) ∧
    S.comp S = -P ∧
    (∀ x y : W, ⟪S x, y⟫ = -⟪x, S y⟫) ∧
    (∀ a : H, (actH a).comp P = ((χ a : ℂ).re) • P + ((χ a : ℂ).im) • S) := by
  dsimp only
  obtain ⟨hre2, him2, hreim⟩ := nonreal_char_trig_sums χ h_nonreal
  have hHne : (Fintype.card H : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := H)
  have hadj : ∀ (a : H) (x y : W), ⟪actH a x, y⟫ = ⟪x, actH a⁻¹ y⟫ := fun a x y => by
    have := horth a x (actH a⁻¹ y)
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply] at this
    exact this
  have hconv_re : ∀ c : H, ∑ a : H, (χ a : ℂ).re * (χ (a⁻¹ * c) : ℂ).re =
      ((Fintype.card H : ℝ) / 2) * (χ c : ℂ).re := by
    intro c
    have hterm : ∀ a : H, (χ a : ℂ).re * (χ (a⁻¹ * c) : ℂ).re =
        (χ a : ℂ).re ^ 2 * (χ c : ℂ).re + (χ a : ℂ).re * (χ a : ℂ).im * (χ c : ℂ).im := by
      intro a
      rw [map_mul, Units.val_mul, Complex.mul_re, char_re_inv, char_im_inv]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, hre2, hreim, zero_mul, add_zero]
  have hconv_im : ∀ c : H, ∑ a : H, (χ a : ℂ).im * (χ (a⁻¹ * c) : ℂ).im =
      -((Fintype.card H : ℝ) / 2) * (χ c : ℂ).re := by
    intro c
    have hterm : ∀ a : H, (χ a : ℂ).im * (χ (a⁻¹ * c) : ℂ).im =
        (χ a : ℂ).re * (χ a : ℂ).im * (χ c : ℂ).im - (χ a : ℂ).im ^ 2 * (χ c : ℂ).re := by
      intro a
      rw [map_mul, Units.val_mul, Complex.mul_im, char_re_inv, char_im_inv]
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, hreim, him2, zero_mul, zero_sub]
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext x
    simp only [LinearMap.comp_apply, realCharProj, LinearMap.smul_apply, LinearMap.sum_apply]
    calc (2 / (Fintype.card H : ℝ)) • ∑ a : H, (χ a : ℂ).re •
          actH a ((2 / (Fintype.card H : ℝ)) • ∑ b : H, (χ b : ℂ).re • actH b x)
        = ((2 / (Fintype.card H : ℝ)) * (2 / (Fintype.card H : ℝ))) •
            ∑ a : H, ∑ b : H, ((χ a : ℂ).re * (χ b : ℂ).re) • actH (a * b) x := by
          have hinner : ∀ a : H, (χ a : ℂ).re •
              actH a ((2 / (Fintype.card H : ℝ)) • ∑ b : H, (χ b : ℂ).re • actH b x) =
              (2 / (Fintype.card H : ℝ)) •
                ∑ b : H, ((χ a : ℂ).re * (χ b : ℂ).re) • actH (a * b) x := fun a => by
            rw [map_smul, map_sum, smul_comm ((χ a : ℂ).re) (2 / (Fintype.card H : ℝ)),
              Finset.smul_sum]
            congr 1
            refine Finset.sum_congr rfl fun b _ => by
              rw [map_smul, smul_smul, map_mul, Module.End.mul_apply]
          simp_rw [hinner, ← Finset.smul_sum, smul_smul]
      _ = ((2 / (Fintype.card H : ℝ)) * (2 / (Fintype.card H : ℝ))) •
            ∑ c : H, (∑ a : H, (χ a : ℂ).re * (χ (a⁻¹ * c) : ℂ).re) • actH c x := by
          congr 1
          have hre : (∑ a : H, ∑ b : H, ((χ a : ℂ).re * (χ b : ℂ).re) • actH (a * b) x) =
              ∑ a : H, ∑ c : H, ((χ a : ℂ).re * (χ (a⁻¹ * c) : ℂ).re) • actH c x := by
            refine Finset.sum_congr rfl fun a _ => ?_
            refine Fintype.sum_equiv (Equiv.mulLeft a) _ _ fun b => ?_
            change ((χ a : ℂ).re * (χ b : ℂ).re) • actH (a * b) x =
              ((χ a : ℂ).re * (χ (a⁻¹ * (a * b)) : ℂ).re) • actH (a * b) x
            rw [inv_mul_cancel_left]
          rw [hre, Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => by rw [Finset.sum_smul]
      _ = (2 / (Fintype.card H : ℝ)) • ∑ c : H, (χ c : ℂ).re • actH c x := by
          simp_rw [hconv_re, ← smul_smul, ← Finset.smul_sum, smul_smul]
          congr 1
          field_simp [hHne]
  · intro x y
    simp only [realCharProj, LinearMap.smul_apply, LinearMap.sum_apply, real_inner_smul_left,
      real_inner_smul_right, sum_inner, inner_sum]
    congr 1
    refine Fintype.sum_equiv (Equiv.inv H) _ _ fun a => ?_
    simp only [Equiv.inv_apply, hadj, char_re_inv]
  · ext x
    simp only [LinearMap.comp_apply, LinearMap.neg_apply, realCharStruct, realCharProj,
      LinearMap.smul_apply, LinearMap.sum_apply]
    calc (2 / (Fintype.card H : ℝ)) • ∑ a : H, (χ a : ℂ).im •
          actH a ((2 / (Fintype.card H : ℝ)) • ∑ b : H, (χ b : ℂ).im • actH b x)
        = ((2 / (Fintype.card H : ℝ)) * (2 / (Fintype.card H : ℝ))) •
            ∑ a : H, ∑ b : H, ((χ a : ℂ).im * (χ b : ℂ).im) • actH (a * b) x := by
          have hinner : ∀ a : H, (χ a : ℂ).im •
              actH a ((2 / (Fintype.card H : ℝ)) • ∑ b : H, (χ b : ℂ).im • actH b x) =
              (2 / (Fintype.card H : ℝ)) •
                ∑ b : H, ((χ a : ℂ).im * (χ b : ℂ).im) • actH (a * b) x := fun a => by
            rw [map_smul, map_sum, smul_comm ((χ a : ℂ).im) (2 / (Fintype.card H : ℝ)),
              Finset.smul_sum]
            congr 1
            refine Finset.sum_congr rfl fun b _ => by
              rw [map_smul, smul_smul, map_mul, Module.End.mul_apply]
          simp_rw [hinner, ← Finset.smul_sum, smul_smul]
      _ = ((2 / (Fintype.card H : ℝ)) * (2 / (Fintype.card H : ℝ))) •
            ∑ c : H, (∑ a : H, (χ a : ℂ).im * (χ (a⁻¹ * c) : ℂ).im) • actH c x := by
          congr 1
          have hre : (∑ a : H, ∑ b : H, ((χ a : ℂ).im * (χ b : ℂ).im) • actH (a * b) x) =
              ∑ a : H, ∑ c : H, ((χ a : ℂ).im * (χ (a⁻¹ * c) : ℂ).im) • actH c x := by
            refine Finset.sum_congr rfl fun a _ => ?_
            refine Fintype.sum_equiv (Equiv.mulLeft a) _ _ fun b => ?_
            change ((χ a : ℂ).im * (χ b : ℂ).im) • actH (a * b) x =
              ((χ a : ℂ).im * (χ (a⁻¹ * (a * b)) : ℂ).im) • actH (a * b) x
            rw [inv_mul_cancel_left]
          rw [hre, Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => by rw [Finset.sum_smul]
      _ = -((2 / (Fintype.card H : ℝ)) • ∑ c : H, (χ c : ℂ).re • actH c x) := by
          simp_rw [hconv_im, ← smul_smul, ← Finset.smul_sum, smul_smul, ← neg_smul]
          congr 1
          field_simp [hHne]
  · intro x y
    simp only [realCharStruct, LinearMap.smul_apply, LinearMap.sum_apply, real_inner_smul_left,
      real_inner_smul_right, sum_inner, inner_sum, ← mul_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Fintype.sum_equiv (Equiv.inv H) _ _ fun a => ?_
    simp only [Equiv.inv_apply, hadj, char_im_inv]
    ring
  · intro a
    ext x
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, realCharProj,
      realCharStruct, LinearMap.sum_apply]
    rw [map_smul, map_sum]
    simp_rw [map_smul]
    calc (2 / (Fintype.card H : ℝ)) • ∑ b : H, (χ b : ℂ).re • actH a (actH b x)
        = (2 / (Fintype.card H : ℝ)) • ∑ c : H, (χ (a⁻¹ * c) : ℂ).re • actH c x := by
          congr 1
          refine Fintype.sum_equiv (Equiv.mulLeft a) _ _ fun b => ?_
          change (χ b : ℂ).re • actH a (actH b x) =
            (χ (a⁻¹ * (a * b)) : ℂ).re • actH (a * b) x
          rw [inv_mul_cancel_left, map_mul, Module.End.mul_apply]
      _ = (2 / (Fintype.card H : ℝ)) •
            ∑ c : H, (((χ a : ℂ).re * (χ c : ℂ).re) • actH c x +
              ((χ a : ℂ).im * (χ c : ℂ).im) • actH c x) := by
          congr 1
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [map_mul, Units.val_mul, Complex.mul_re, char_re_inv, char_im_inv, ← add_smul]
          congr 1; ring
      _ = (χ a : ℂ).re • ((2 / (Fintype.card H : ℝ)) • ∑ c : H, (χ c : ℂ).re • actH c x) +
          (χ a : ℂ).im • ((2 / (Fintype.card H : ℝ)) • ∑ c : H, (χ c : ℂ).im • actH c x) := by
          rw [Finset.sum_add_distrib, smul_add]
          congr 1 <;>
            · simp_rw [← smul_smul, ← Finset.smul_sum, smul_comm (2 / (Fintype.card H : ℝ))]

theorem quat_mat2_and_char_block_iso_proof :
    (Function.Injective quatToMat2 ∧
      (∀ q₁ q₂ : Quaternion ℝ, quatToMat2 (q₁ * q₂) = quatToMat2 q₁ * quatToMat2 q₂) ∧
      (∀ q : Quaternion ℝ, (quatToMat2 q).conjTranspose = quatToMat2 (star q)) ∧
      (∀ q : Quaternion ℝ, normTrace2 ((quatToMat2 q).conjTranspose * quatToMat2 q) = (q.normSq : ℂ))) ∧
    (∀ {H W : Type} [Group H] [Fintype H]
      [NormedAddCommGroup W] [InnerProductSpace ℝ W]
      (actH : H →* (W →ₗ[ℝ] W))
      (_horth : ∀ (a : H) (x y : W), ⟪actH a x, actH a y⟫ = ⟪x, y⟫)
      (χ : H →* ℂˣ) (_h_nonreal : χ * χ ≠ 1),
      let P := realCharProj (fun a => actH a) χ
      let S := realCharStruct (fun a => actH a) χ
      P.comp P = P ∧
      (∀ x y : W, ⟪P x, y⟫ = ⟪x, P y⟫) ∧
      S.comp S = -P ∧
      (∀ x y : W, ⟪S x, y⟫ = -⟪x, S y⟫) ∧
      (∀ a : H, (actH a).comp P = ((χ a : ℂ).re) • P + ((χ a : ℂ).im) • S)) := by
  constructor
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro q₁ q₂ hEq
      have h00 := congr_fun (congr_fun hEq 0) 0
      have h01 := congr_fun (congr_fun hEq 0) 1
      simp only [quatToMat2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at h00 h01
      ext
      · exact congr_arg Complex.re h00
      · exact congr_arg Complex.im h00
      · exact congr_arg Complex.re h01
      · exact congr_arg Complex.im h01
    · intro q₁ q₂
      ext i j
      fin_cases i <;> fin_cases j <;>
        · simp [quatToMat2, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff]
          constructor <;> ring
    · intro q
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [quatToMat2, Matrix.conjTranspose_apply, Complex.ext_iff]
    · intro q
      simp only [normTrace2, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply,
        Matrix.conjTranspose_apply, quatToMat2, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Quaternion.normSq_def', Complex.ext_iff]
      simp [Complex.div_ofNat, sq]
      constructor <;> ring
  · intro H W _ _ _ _ actH horth χ h_nonreal
    exact realCharProj_struct_props actH horth χ h_nonreal

/-! ### Section 3.4: Compressed-Trace Fixation & All Four Proposition 3.1 Axis Extractions -/

theorem compressed_trace_proj_fixes_subspace_proof {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (P : W →ₗ[ℝ] W) (hP_idem : P.comp P = P) (hP_sa : ∀ x y : W, ⟪P x, y⟫ = ⟪x, P y⟫)
    {m : ℕ} (v : Fin m → W) (hv : Orthonormal ℝ v)
    (htrace : ∑ ℓ : Fin m, ⟪P (v ℓ), v ℓ⟫ = (m : ℝ)) :
    ∀ ℓ : Fin m, P (v ℓ) = v ℓ := by
  have hP2 : ∀ x : W, P (P x) = P x := fun x => LinearMap.ext_iff.mp hP_idem x
  have hdef : ∀ ℓ : Fin m, ‖v ℓ - P (v ℓ)‖ ^ 2 = 1 - ⟪P (v ℓ), v ℓ⟫ := by
    intro ℓ
    have hv1 : ‖v ℓ‖ = 1 := hv.1 ℓ
    have hPnorm : ⟪P (v ℓ), P (v ℓ)⟫ = ⟪P (v ℓ), v ℓ⟫ := by
      rw [hP_sa, hP2, real_inner_comm]
    calc ‖v ℓ - P (v ℓ)‖ ^ 2
        = ⟪v ℓ - P (v ℓ), v ℓ - P (v ℓ)⟫ := (real_inner_self_eq_norm_sq _).symm
      _ = ⟪v ℓ, v ℓ⟫ - ⟪v ℓ, P (v ℓ)⟫ - ⟪P (v ℓ), v ℓ⟫ + ⟪P (v ℓ), P (v ℓ)⟫ := by
            rw [inner_sub_left, inner_sub_right, inner_sub_right]; ring
      _ = ‖v ℓ‖ ^ 2 - ⟪P (v ℓ), v ℓ⟫ - ⟪P (v ℓ), v ℓ⟫ + ⟪P (v ℓ), v ℓ⟫ := by
            have hc : ⟪v ℓ, P (v ℓ)⟫ = ⟪P (v ℓ), v ℓ⟫ := real_inner_comm _ _
            rw [real_inner_self_eq_norm_sq, hc, hPnorm]
      _ = 1 - ⟪P (v ℓ), v ℓ⟫ := by rw [hv1]; ring
  have hsum0 : ∑ ℓ : Fin m, ‖v ℓ - P (v ℓ)‖ ^ 2 = 0 := by
    simp_rw [hdef]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, htrace, sub_self]
  intro ℓ
  have hsq0 : ‖v ℓ - P (v ℓ)‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).mp hsum0 ℓ (Finset.mem_univ ℓ)
  have hnorm0 : ‖v ℓ - P (v ℓ)‖ = 0 := sq_eq_zero_iff.mp hsq0
  exact (sub_eq_zero.mp (norm_eq_zero.mp hnorm0)).symm

lemma involution_pos_eigenspace_dim {W : Type*}
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (T F : W →ₗ[ℝ] W) (hT : T.comp T = LinearMap.id)
    (hF_bij : Function.Bijective F)
    (hanti : F.comp T = -(T.comp F)) :
    2 * Module.finrank ℝ (LinearMap.ker (T - LinearMap.id)) = Module.finrank ℝ W := by
  let Upos : Submodule ℝ W := LinearMap.ker (T - LinearMap.id)
  let Uneg : Submodule ℝ W := LinearMap.ker (T + LinearMap.id)
  have hT_apply : ∀ x : W, T (T x) = x := fun x => LinearMap.ext_iff.mp hT x
  have hF_anti : ∀ x : W, F (T x) = -T (F x) := fun x => by
    have := LinearMap.ext_iff.mp hanti x
    simpa using this
  have hcompl : IsCompl Upos Uneg := by
    rw [isCompl_iff]
    constructor
    · rw [disjoint_iff]
      ext x
      simp only [Submodule.mem_inf, Submodule.mem_bot, Upos, Uneg, LinearMap.mem_ker,
        LinearMap.sub_apply, LinearMap.add_apply, LinearMap.id_apply]
      constructor
      · rintro ⟨h1, h2⟩
        have hTx1 : T x = x := sub_eq_zero.mp h1
        have : (2 : ℝ) • x = 0 := by
          calc (2 : ℝ) • x = x + x := two_smul ℝ x
            _ = T x + x := by rw [hTx1]
            _ = 0 := h2
        exact (smul_eq_zero.mp this).resolve_left (by norm_num)
      · rintro rfl; simp
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      have hx : x = ((1 / 2 : ℝ) • (x + T x)) + ((1 / 2 : ℝ) • (x - T x)) := by
        rw [← smul_add]
        have : (x + T x) + (x - T x) = (2 : ℝ) • x := by
          rw [two_smul]; abel
        rw [this, smul_smul]; norm_num
      rw [hx]
      refine Submodule.add_mem_sup ?_ ?_
      · simp only [Upos, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, map_smul,
          map_add, hT_apply]
        module
      · simp only [Uneg, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply, map_smul,
          map_sub, hT_apply]
        module
  let eF : W ≃ₗ[ℝ] W := LinearEquiv.ofBijective F hF_bij
  have hF_pos_neg : ∀ x : W, x ∈ Upos → F x ∈ Uneg := by
    intro x hx
    have hTx : T x = x := sub_eq_zero.mp hx
    simp only [Uneg, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply]
    have := hF_anti x
    rw [hTx] at this
    calc T (F x) + F x = T (F x) + (-T (F x)) := by rw [← this]
      _ = 0 := add_neg_cancel _
  have hFinv_neg_pos : ∀ y : W, y ∈ Uneg → eF.symm y ∈ Upos := by
    intro y hy
    have hTy : T y = -y := eq_neg_of_add_eq_zero_left hy
    simp only [Upos, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply]
    apply eF.injective
    have heF_eq : ∀ z : W, eF z = F z := fun _ => rfl
    rw [map_sub, heF_eq, heF_eq, hF_anti, show F (eF.symm y) = y from eF.apply_symm_apply y, hTy,
      map_zero]
    abel
  let eSub : Upos ≃ₗ[ℝ] Uneg :=
    { toFun := fun x => ⟨F x.1, hF_pos_neg x.1 x.2⟩
      map_add' := fun _ _ => Subtype.ext (map_add F _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul F _ _)
      invFun := fun y => ⟨eF.symm y.1, hFinv_neg_pos y.1 y.2⟩
      left_inv := fun x => Subtype.ext (eF.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (eF.apply_symm_apply y.1) }
  have hsum : Module.finrank ℝ Upos + Module.finrank ℝ Uneg = Module.finrank ℝ W :=
    Submodule.finrank_add_eq_of_isCompl hcompl
  rw [← eSub.finrank_eq] at hsum
  change 2 * Module.finrank ℝ Upos = Module.finrank ℝ W
  omega

lemma exists_orthonormal_fin {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] (r : ℕ) (hr : r ≤ Module.finrank ℝ U) :
    ∃ v : Fin r → U, Orthonormal ℝ v := by
  let b := stdOrthonormalBasis ℝ U
  refine ⟨fun i => b ⟨i.val, lt_of_lt_of_le i.isLt hr⟩, ?_⟩
  rw [orthonormal_iff_ite]
  intro i j
  rw [orthonormal_iff_ite.mp b.orthonormal]
  have hiff : (⟨i.val, lt_of_lt_of_le i.isLt hr⟩ : Fin (Module.finrank ℝ U)) =
      ⟨j.val, lt_of_lt_of_le j.isLt hr⟩ ↔ i = j := by
    simp [Fin.ext_iff]
  simp [hiff]

lemma exists_complex_orthonormal_fin :
    ∀ k : ℕ, ∀ {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
      [FiniteDimensional ℝ U]
      (S : U →ₗ[ℝ] U) (_hS_sq : S.comp S = -LinearMap.id)
      (_hS_skew : ∀ x y : U, ⟪S x, y⟫ = -⟪x, S y⟫)
      (_hdim : 2 * k ≤ Module.finrank ℝ U),
      ∃ xi : Fin k → U,
        (∀ i j : Fin k, ⟪xi i, xi j⟫ = if i = j then 1 else 0) ∧
        (∀ i j : Fin k, ⟪S (xi i), xi j⟫ = 0) := by
  intro k
  induction k with
  | zero =>
    intro U _ _ _ _ _ _ _
    exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ k ih =>
    intro U _ _ _ S hS_sq hS_skew hdim
    classical
    have hS2 : ∀ x : U, S (S x) = -x := fun x => by
      have := LinearMap.ext_iff.mp hS_sq x; simpa using this
    obtain ⟨u0, hu0⟩ := exists_orthonormal_fin (U := U) 1 (by omega)
    let u : U := u0 0
    have hu_norm : ‖u‖ = 1 := hu0.1 0
    have hu_self : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu_norm]; norm_num
    have hu_Su : ⟪S u, u⟫ = 0 := by
      have h1 := hS_skew u u
      have h2 := real_inner_comm (S u) u
      linarith
    let P2 : Submodule ℝ U := Submodule.span ℝ {u, S u}
    let U' : Submodule ℝ U := P2ᗮ
    have hP2_dim : Module.finrank ℝ P2 ≤ 2 := by
      let φ : (ℝ × ℝ) →ₗ[ℝ] U :=
        { toFun := fun p => p.1 • u + p.2 • S u
          map_add' := fun p q => by simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel
          map_smul' := fun c p => by simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply,
            smul_add, smul_smul, smul_eq_mul] }
      have hle : P2 ≤ LinearMap.range φ := by
        rw [Submodule.span_le]
        rintro z (rfl | rfl)
        · exact ⟨(1, 0), by simp [φ]⟩
        · exact ⟨(0, 1), by simp [φ]⟩
      calc Module.finrank ℝ P2 ≤ Module.finrank ℝ (LinearMap.range φ) := Submodule.finrank_mono hle
        _ ≤ Module.finrank ℝ (ℝ × ℝ) := LinearMap.finrank_range_le φ
        _ = 2 := by rw [Module.finrank_prod, Module.finrank_self]
    have hU'_dim : 2 * k ≤ Module.finrank ℝ U' := by
      have hadd := Submodule.finrank_add_finrank_orthogonal P2
      change Module.finrank ℝ P2 + Module.finrank ℝ U' = Module.finrank ℝ U at hadd
      omega
    have hS_pres : ∀ x : U, x ∈ U' → S x ∈ U' := by
      intro x hx
      rw [Submodule.mem_orthogonal] at hx ⊢
      intro y hy
      have hSy : S y ∈ P2 := by
        refine Submodule.span_induction (p := fun z _ => S z ∈ P2) ?_ ?_ ?_ ?_ hy
        · rintro z (rfl | rfl)
          · exact Submodule.subset_span (by simp)
          · rw [hS2]
            exact Submodule.neg_mem P2 (Submodule.subset_span (by simp))
        · simp
        · intro a b _ _ ha hb; rw [map_add]; exact Submodule.add_mem P2 ha hb
        · intro c a _ ha; rw [map_smul]; exact Submodule.smul_mem P2 c ha
      rw [real_inner_comm, hS_skew, real_inner_comm, hx (S y) hSy, neg_zero]
    let S' : U' →ₗ[ℝ] U' :=
      { toFun := fun x => ⟨S x.1, hS_pres x.1 x.2⟩
        map_add' := fun _ _ => Subtype.ext (map_add S _ _)
        map_smul' := fun _ _ => Subtype.ext (map_smul S _ _) }
    have hS'_sq : S'.comp S' = -LinearMap.id := by
      ext x; exact hS2 x.1
    have hS'_skew : ∀ x y : U', ⟪S' x, y⟫ = -⟪x, S' y⟫ := fun x y => hS_skew x.1 y.1
    obtain ⟨xi', hxi'_orth, hxi'_S⟩ := ih S' hS'_sq hS'_skew hU'_dim
    let xi : Fin (k + 1) → U := Fin.cons u (fun i => (xi' i).1)
    have hmem_u : u ∈ P2 := Submodule.subset_span (by simp)
    have hmem_Su : S u ∈ P2 := Submodule.subset_span (by simp)
    refine ⟨xi, ?_, ?_⟩
    · intro i j
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · simp [xi, hu_norm]
      · simp only [xi, Fin.cons_zero, Fin.cons_succ, (Fin.succ_ne_zero j').symm, ↓reduceIte]
        exact (Submodule.mem_orthogonal P2 _).mp (xi' j').2 u hmem_u
      · simp only [xi, Fin.cons_zero, Fin.cons_succ, Fin.succ_ne_zero, ↓reduceIte]
        rw [real_inner_comm]
        exact (Submodule.mem_orthogonal P2 _).mp (xi' i').2 u hmem_u
      · simp only [xi, Fin.cons_succ, Fin.succ_inj]
        exact hxi'_orth i' j'
    · intro i j
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · simp [xi, hu_Su]
      · simp only [xi, Fin.cons_zero, Fin.cons_succ]
        exact (Submodule.mem_orthogonal P2 _).mp (xi' j').2 (S u) hmem_Su
      · simp only [xi, Fin.cons_zero, Fin.cons_succ]
        rw [hS_skew, real_inner_comm]
        have := (Submodule.mem_orthogonal P2 _).mp (xi' i').2 (S u) hmem_Su
        linarith
      · simp only [xi, Fin.cons_succ]
        exact hxi'_S i' j'

lemma quat_bimodule_centralizer_dim {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (L : QuatActionOps W false) (R : QuatActionOps W true)
    (cII : L.Iop.comp R.Iop = R.Iop.comp L.Iop)
    (cIJ : L.Iop.comp R.Jop = R.Jop.comp L.Iop)
    (cJI : L.Jop.comp R.Iop = R.Iop.comp L.Jop)
    (cJJ : L.Jop.comp R.Jop = R.Jop.comp L.Jop) :
    let U₁ : Submodule ℝ W :=
      LinearMap.ker ((-L.Iop.comp R.Iop) - LinearMap.id) ⊓
      LinearMap.ker ((-L.Jop.comp R.Jop) - LinearMap.id)
    4 * Module.finrank ℝ U₁ = Module.finrank ℝ W ∧
      ∀ x ∈ U₁, ∀ q : Quaternion ℝ, R.apply q x = L.apply q x := by
  intro U₁
  have hLI2 : ∀ x : W, L.Iop (L.Iop x) = -x := fun x => by
    have := LinearMap.ext_iff.mp L.I_sq x; simpa using this
  have hLJ2 : ∀ x : W, L.Jop (L.Jop x) = -x := fun x => by
    have := LinearMap.ext_iff.mp L.J_sq x; simpa using this
  have hRI2 : ∀ x : W, R.Iop (R.Iop x) = -x := fun x => by
    have := LinearMap.ext_iff.mp R.I_sq x; simpa using this
  have hRJ2 : ∀ x : W, R.Jop (R.Jop x) = -x := fun x => by
    have := LinearMap.ext_iff.mp R.J_sq x; simpa using this
  have hLIJ : ∀ x : W, L.Iop (L.Jop x) = L.Kop x := fun x => by
    have := LinearMap.ext_iff.mp L.IJ_eq x; simpa using this
  have hLJI : ∀ x : W, L.Jop (L.Iop x) = -L.Kop x := fun x => by
    have h2 := LinearMap.ext_iff.mp L.KI_eq x
    simp only [LinearMap.comp_apply, Bool.false_eq_true, ↓reduceIte] at h2
    calc L.Jop (L.Iop x) = -L.Iop (L.Iop (L.Jop (L.Iop x))) := by rw [hLI2, neg_neg]
      _ = -L.Iop (L.Kop (L.Iop x)) := by rw [hLIJ]
      _ = -L.Iop (L.Jop x) := by rw [h2]
      _ = -L.Kop x := by rw [hLIJ]
  have hRIJ : ∀ x : W, R.Iop (R.Jop x) = -R.Kop x := fun x => by
    have := LinearMap.ext_iff.mp R.IJ_eq x; simpa using this
  have hRJI : ∀ x : W, R.Jop (R.Iop x) = R.Kop x := fun x => by
    have h2 := LinearMap.ext_iff.mp R.KI_eq x
    simp only [LinearMap.comp_apply, ↓reduceIte, LinearMap.neg_apply] at h2
    calc R.Jop (R.Iop x) = -R.Iop (R.Iop (R.Jop (R.Iop x))) := by rw [hRI2, neg_neg]
      _ = -R.Iop (-R.Kop (R.Iop x)) := by rw [hRIJ]
      _ = R.Iop (R.Kop (R.Iop x)) := by rw [map_neg, neg_neg]
      _ = R.Iop (-R.Jop x) := by rw [h2]
      _ = -R.Iop (R.Jop x) := by rw [map_neg]
      _ = -(-R.Kop x) := by rw [hRIJ]
      _ = R.Kop x := neg_neg _
  have hcII : ∀ x : W, L.Iop (R.Iop x) = R.Iop (L.Iop x) := fun x => LinearMap.ext_iff.mp cII x
  have hcIJ : ∀ x : W, L.Iop (R.Jop x) = R.Jop (L.Iop x) := fun x => LinearMap.ext_iff.mp cIJ x
  have hcJI : ∀ x : W, L.Jop (R.Iop x) = R.Iop (L.Jop x) := fun x => LinearMap.ext_iff.mp cJI x
  have hcJJ : ∀ x : W, L.Jop (R.Jop x) = R.Jop (L.Jop x) := fun x => LinearMap.ext_iff.mp cJJ x
  let T₁ : W →ₗ[ℝ] W := -L.Iop.comp R.Iop
  have hT₁_sq : T₁.comp T₁ = LinearMap.id := by
    ext x
    change -(L.Iop (R.Iop (-(L.Iop (R.Iop x))))) = x
    rw [map_neg, map_neg, neg_neg, ← hcII (R.Iop x), hLI2, hRI2, neg_neg]
  have hLJ_bij : Function.Bijective L.Jop := by
    refine ⟨fun x y h => ?_, fun y => ⟨-L.Jop y, by rw [map_neg, hLJ2, neg_neg]⟩⟩
    have := congr_arg L.Jop h; rw [hLJ2, hLJ2] at this; exact neg_inj.mp this
  have hT₁_anti : L.Jop.comp T₁ = -(T₁.comp L.Jop) := by
    ext x
    change L.Jop (-(L.Iop (R.Iop x))) = -(-(L.Iop (R.Iop (L.Jop x))))
    rw [map_neg, neg_neg, hLJI, neg_neg, ← hLIJ, hcJI]
  let W₁ : Submodule ℝ W := LinearMap.ker (T₁ - LinearMap.id)
  have hW₁_dim : 2 * Module.finrank ℝ W₁ = Module.finrank ℝ W :=
    involution_pos_eigenspace_dim T₁ L.Jop hT₁_sq hLJ_bij hT₁_anti
  let T₂ : W →ₗ[ℝ] W := -L.Jop.comp R.Jop
  have hT₂_pres : ∀ x : W, x ∈ W₁ → T₂ x ∈ W₁ := by
    intro x hx
    have hx1 : -L.Iop (R.Iop x) = x := sub_eq_zero.mp hx
    change -(L.Iop (R.Iop (-(L.Jop (R.Jop x))))) - (-(L.Jop (R.Jop x))) = 0
    have hcalc : L.Iop (R.Iop (L.Jop (R.Jop x))) = L.Jop (R.Jop (L.Iop (R.Iop x))) := by
      calc L.Iop (R.Iop (L.Jop (R.Jop x)))
          = L.Iop (L.Jop (R.Iop (R.Jop x))) := by rw [← hcJI]
        _ = L.Kop (-R.Kop x) := by rw [hLIJ, hRIJ]
        _ = -L.Kop (R.Kop x) := by rw [map_neg]
        _ = L.Jop (L.Iop (R.Jop (R.Iop x))) := by rw [hLJI, hRJI]
        _ = L.Jop (R.Jop (L.Iop (R.Iop x))) := by rw [hcIJ]
    have hneg : L.Iop (R.Iop x) = -x := by
      have := congr_arg Neg.neg hx1; simpa using this
    rw [map_neg, map_neg, neg_neg, hcalc, hneg, map_neg, map_neg]; abel
  have hLI_pres : ∀ x : W, x ∈ W₁ → L.Iop x ∈ W₁ := by
    intro x hx
    have hx1 : -L.Iop (R.Iop x) = x := sub_eq_zero.mp hx
    change -(L.Iop (R.Iop (L.Iop x))) - L.Iop x = 0
    rw [← hcII, ← map_neg, hx1, sub_self]
  let T₂' : W₁ →ₗ[ℝ] W₁ :=
    { toFun := fun x => ⟨T₂ x.1, hT₂_pres x.1 x.2⟩
      map_add' := fun _ _ => Subtype.ext (map_add T₂ _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul T₂ _ _) }
  let LI' : W₁ →ₗ[ℝ] W₁ :=
    { toFun := fun x => ⟨L.Iop x.1, hLI_pres x.1 x.2⟩
      map_add' := fun _ _ => Subtype.ext (map_add L.Iop _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul L.Iop _ _) }
  have hT₂'_sq : T₂'.comp T₂' = LinearMap.id := by
    ext x
    change -(L.Jop (R.Jop (-(L.Jop (R.Jop x.1))))) = x.1
    rw [map_neg, map_neg, neg_neg, ← hcJJ (R.Jop x.1), hLJ2, hRJ2, neg_neg]
  have hLI'_bij : Function.Bijective LI' := by
    refine ⟨fun x y h => Subtype.ext ?_, fun y => ⟨⟨-L.Iop y.1, Submodule.neg_mem _ (hLI_pres y.1 y.2)⟩,
      Subtype.ext (by change L.Iop (-L.Iop y.1) = y.1; rw [map_neg, hLI2, neg_neg])⟩⟩
    have h1 : L.Iop x.1 = L.Iop y.1 := congr_arg Subtype.val h
    have := congr_arg L.Iop h1; rw [hLI2, hLI2] at this; exact neg_inj.mp this
  have hT₂'_anti : LI'.comp T₂' = -(T₂'.comp LI') := by
    ext x
    change L.Iop (-L.Jop (R.Jop x.1)) = -(-L.Jop (R.Jop (L.Iop x.1)))
    rw [map_neg, neg_neg, hLIJ, ← hcIJ, hLJI]
  have hU₁'_dim : 2 * Module.finrank ℝ (LinearMap.ker (T₂' - LinearMap.id)) = Module.finrank ℝ W₁ :=
    involution_pos_eigenspace_dim T₂' LI' hT₂'_sq hLI'_bij hT₂'_anti
  let eU : LinearMap.ker (T₂' - LinearMap.id) ≃ₗ[ℝ] U₁ :=
    { toFun := fun x => ⟨x.1.1, x.1.2, by
        have h : T₂ x.1.1 - x.1.1 = 0 := congr_arg Subtype.val x.2
        exact h⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun y => ⟨⟨y.1, y.2.1⟩, Subtype.ext y.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hdim_final : 4 * Module.finrank ℝ U₁ = Module.finrank ℝ W := by
    rw [← eU.finrank_eq]; omega
  refine ⟨hdim_final, fun x hx q => ?_⟩
  have hRI_eq : R.Iop x = L.Iop x := by
    have h1 : -L.Iop (R.Iop x) = x := sub_eq_zero.mp hx.1
    calc R.Iop x = -L.Iop (L.Iop (R.Iop x)) := by rw [hLI2, neg_neg]
      _ = L.Iop (-L.Iop (R.Iop x)) := by rw [map_neg]
      _ = L.Iop x := by rw [h1]
  have hRJ_eq : R.Jop x = L.Jop x := by
    have h2 : -L.Jop (R.Jop x) = x := sub_eq_zero.mp hx.2
    calc R.Jop x = -L.Jop (L.Jop (R.Jop x)) := by rw [hLJ2, neg_neg]
      _ = L.Jop (-L.Jop (R.Jop x)) := by rw [map_neg]
      _ = L.Jop x := by rw [h2]
  have hRK_eq : R.Kop x = L.Kop x := by
    calc R.Kop x = -R.Iop (R.Jop x) := by rw [hRIJ, neg_neg]
      _ = -R.Iop (L.Jop x) := by rw [hRJ_eq]
      _ = -L.Jop (R.Iop x) := by rw [← hcJI]
      _ = -L.Jop (L.Iop x) := by rw [hRI_eq]
      _ = -(-L.Kop x) := by rw [hLJI]
      _ = L.Kop x := neg_neg _
  simp only [QuatActionOps.apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    hRI_eq, hRJ_eq, hRK_eq]

/-- **Proposition 3.1(i):** All three field direction extractions (`d = 4`, `d = 2 Δ = 1`,
and `d = 2 Δ ≠ 1` with `S = realCharStruct actC0 eta` CONSTRUCTED from `C_0` compressed trace
and `E_ex² = -I`). -/
theorem prop_3_1_field_directions_proof :
    (∀ (r : ℕ) (D : QuatBimoduleSpace r),
      Nonempty (QuatFieldDirections D.W D.leftOps D.rightOps r)) ∧
    (∀ (r : ℕ) (D : SplitCMCommonEntrySpace r),
      Nonempty (CircleFieldDirections D.W D.leftOps D.R_i r)) ∧
    (∀ (r : ℕ) (D : SplitCMMatrixSpace r),
      Nonempty (MatrixFieldDirections D.W D.leftOps
        (realCharStruct (fun c => D.actC0 c) D.eta) D.R_i r)) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Case 1: `d = 4`
    intro r D
    obtain ⟨hdim, hequiv⟩ := quat_bimodule_centralizer_dim D.leftOps D.rightOps
      D.comm_II D.comm_IJ D.comm_JI D.comm_JJ
    set U₁ : Submodule ℝ D.W :=
      LinearMap.ker ((-D.leftOps.Iop.comp D.rightOps.Iop) - LinearMap.id) ⊓
      LinearMap.ker ((-D.leftOps.Jop.comp D.rightOps.Jop) - LinearMap.id)
    have hr_le : r ≤ Module.finrank ℝ U₁ := by have := D.dim_ge; omega
    obtain ⟨v, hv⟩ := exists_orthonormal_fin (U := U₁) r hr_le
    refine ⟨⟨⟨fun i => (v i).1, ?_⟩, fun m q => hequiv (v m).1 (v m).2 q⟩⟩
    rw [orthonormal_iff_ite] at hv ⊢
    exact hv
  · -- Case 2: `d = 2, Δ = 1`
    intro r D
    have hLI2 : ∀ x : D.W, D.leftOps.Iop (D.leftOps.Iop x) = -x := fun x => by
      have := LinearMap.ext_iff.mp D.leftOps.I_sq x; simpa using this
    have hLJ2 : ∀ x : D.W, D.leftOps.Jop (D.leftOps.Jop x) = -x := fun x => by
      have := LinearMap.ext_iff.mp D.leftOps.J_sq x; simpa using this
    have hRi2 : ∀ x : D.W, D.R_i (D.R_i x) = -x := fun x => by
      have := LinearMap.ext_iff.mp D.R_i_sq x; simpa using this
    have hcLI : ∀ x : D.W, D.leftOps.Iop (D.R_i x) = D.R_i (D.leftOps.Iop x) :=
      fun x => LinearMap.ext_iff.mp D.comm_LI x
    have hcLJ : ∀ x : D.W, D.leftOps.Jop (D.R_i x) = D.R_i (D.leftOps.Jop x) :=
      fun x => LinearMap.ext_iff.mp D.comm_LJ x
    have hLJI : ∀ x : D.W, D.leftOps.Jop (D.leftOps.Iop x) = -D.leftOps.Iop (D.leftOps.Jop x) := by
      intro x
      have h1 : D.leftOps.Iop (D.leftOps.Jop (D.leftOps.Iop x)) = D.leftOps.Kop (D.leftOps.Iop x) := by
        have := LinearMap.ext_iff.mp D.leftOps.IJ_eq (D.leftOps.Iop x); simpa using this
      have h2 : D.leftOps.Kop (D.leftOps.Iop x) = D.leftOps.Jop x := by
        have := LinearMap.ext_iff.mp D.leftOps.KI_eq x; simpa using this
      calc D.leftOps.Jop (D.leftOps.Iop x)
          = -D.leftOps.Iop (D.leftOps.Iop (D.leftOps.Jop (D.leftOps.Iop x))) := by rw [hLI2, neg_neg]
        _ = -D.leftOps.Iop (D.leftOps.Kop (D.leftOps.Iop x)) := by rw [h1]
        _ = -D.leftOps.Iop (D.leftOps.Jop x) := by rw [h2]
    let T : D.W →ₗ[ℝ] D.W := -D.leftOps.Iop.comp D.R_i
    have hT_sq : T.comp T = LinearMap.id := by
      ext x
      change -(D.leftOps.Iop (D.R_i (-(D.leftOps.Iop (D.R_i x))))) = x
      rw [map_neg, map_neg, neg_neg, ← hcLI (D.R_i x), hLI2, hRi2, neg_neg]
    have hLJ_bij : Function.Bijective D.leftOps.Jop := by
      refine ⟨fun x y h => ?_, fun y => ⟨-D.leftOps.Jop y, by rw [map_neg, hLJ2, neg_neg]⟩⟩
      have := congr_arg D.leftOps.Jop h; rw [hLJ2, hLJ2] at this; exact neg_inj.mp this
    have hanti : D.leftOps.Jop.comp T = -(T.comp D.leftOps.Jop) := by
      ext x
      change D.leftOps.Jop (-(D.leftOps.Iop (D.R_i x))) = -(-(D.leftOps.Iop (D.R_i (D.leftOps.Jop x))))
      rw [map_neg, hLJI, neg_neg, neg_neg, hcLJ]
    let Upos : Submodule ℝ D.W := LinearMap.ker (T - LinearMap.id)
    have hdim : 2 * Module.finrank ℝ Upos = Module.finrank ℝ D.W :=
      involution_pos_eigenspace_dim T D.leftOps.Jop hT_sq hLJ_bij hanti
    have hr_le : r ≤ Module.finrank ℝ Upos := by have := D.dim_ge; omega
    obtain ⟨v, hv⟩ := exists_orthonormal_fin (U := Upos) r hr_le
    refine ⟨⟨⟨fun i => (v i).1, ?_⟩, fun m => ?_⟩⟩
    · rw [orthonormal_iff_ite] at hv ⊢; exact hv
    · have hm : -D.leftOps.Iop (D.R_i (v m).1) = (v m).1 := sub_eq_zero.mp (v m).2
      calc D.R_i (v m).1 = -D.leftOps.Iop (D.leftOps.Iop (D.R_i (v m).1)) := by rw [hLI2, neg_neg]
        _ = D.leftOps.Iop (-D.leftOps.Iop (D.R_i (v m).1)) := by rw [map_neg]
        _ = D.leftOps.Iop (v m).1 := by rw [hm]
  · -- Case 3: `d = 2, Δ ≠ 1` (CONSTRUCT `S = realCharStruct actC0 eta` from `C_0` compressed trace!)
    intro r D
    set P := realCharProj (fun c => D.actC0 c) D.eta
    set S := realCharStruct (fun c => D.actC0 c) D.eta
    obtain ⟨hP_idem, hP_sa, hS_sq, _, _⟩ :=
      realCharProj_struct_props D.actC0 D.actC0_orth D.eta D.heta_nonreal
    obtain ⟨hre2, _, _⟩ := nonreal_char_trig_sums D.eta D.heta_nonreal
    have hC0ne : (Fintype.card D.C0 : ℝ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero (α := D.C0)
    -- Step 3a: Prove `P` fixes `vBasis` via compressed trace `eq:compressed`!
    have htraceP : ∑ ℓ : Fin (4 * r), ⟪P (D.vBasis ℓ), D.vBasis ℓ⟫ = (4 * r : ℝ) := by
      have hterm : ∀ ℓ : Fin (4 * r),
          ⟪P (D.vBasis ℓ), D.vBasis ℓ⟫ =
            (2 / (Fintype.card D.C0 : ℝ)) *
              ∑ c : D.C0, (D.eta c : ℂ).re * ⟪D.actC0 c (D.vBasis ℓ), D.vBasis ℓ⟫ := by
        intro ℓ
        simp only [P, realCharProj, LinearMap.smul_apply, LinearMap.sum_apply, real_inner_smul_left,
          sum_inner]
      simp_rw [hterm, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, D.compressed_trace]
      have hcalc : (∑ c : D.C0, (D.eta c : ℂ).re * ((4 * r : ℝ) * (D.eta c : ℂ).re)) =
          (4 * r : ℝ) * ((Fintype.card D.C0 : ℝ) / 2) := by
        calc (∑ c : D.C0, (D.eta c : ℂ).re * ((4 * r : ℝ) * (D.eta c : ℂ).re))
            = (4 * r : ℝ) * ∑ c : D.C0, (D.eta c : ℂ).re ^ 2 := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
          _ = (4 * r : ℝ) * ((Fintype.card D.C0 : ℝ) / 2) := by rw [hre2]
      rw [hcalc]
      field_simp [hC0ne]
    have hP_fixes_V : ∀ ℓ : Fin (4 * r), P (D.vBasis ℓ) = D.vBasis ℓ :=
      compressed_trace_proj_fixes_subspace_proof P hP_idem hP_sa D.vBasis D.vBasis_orthonormal
        (by simpa [Nat.cast_mul] using htraceP)
    -- `P` commutes with `actC0`, `L_i`, `L_j`, `R_i`, `E_ex`, hence `P = id`!
    have hP_comm_C0 : ∀ b : D.C0, P.comp (D.actC0 b) = (D.actC0 b).comp P := by
      intro b; ext x
      simp only [P, realCharProj, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply,
        map_smul, map_sum]
      congr 1
      let e : D.C0 ≃ D.C0 :=
        { toFun := fun c => b⁻¹ * c * b
          invFun := fun c => b * c * b⁻¹
          left_inv := fun c => by group
          right_inv := fun c => by group }
      refine Fintype.sum_equiv e _ _ fun c => ?_
      have hconj : D.eta (b⁻¹ * c * b) = D.eta c := by simp [map_mul, mul_comm, mul_assoc]
      have hmul : D.actC0 c (D.actC0 b x) = D.actC0 b (D.actC0 (b⁻¹ * c * b) x) := by
        rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul]
        congr 2; group
      simp only [e, Equiv.coe_fn_mk, hconj, hmul]
    have hP_comm_LI : P.comp D.leftOps.Iop = D.leftOps.Iop.comp P := by
      ext x
      simp only [P, realCharProj, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply,
        map_smul, map_sum]
      congr 1; refine Finset.sum_congr rfl fun c _ => by
        congr 1; exact (LinearMap.ext_iff.mp (D.comm_LI_C0 c) x).symm
    have hP_comm_LJ : P.comp D.leftOps.Jop = D.leftOps.Jop.comp P := by
      ext x
      simp only [P, realCharProj, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply,
        map_smul, map_sum]
      congr 1; refine Finset.sum_congr rfl fun c _ => by
        congr 1; exact (LinearMap.ext_iff.mp (D.comm_LJ_C0 c) x).symm
    have hP_comm_Ri : P.comp D.R_i = D.R_i.comp P := by
      ext x
      simp only [P, realCharProj, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply,
        map_smul, map_sum]
      congr 1; refine Finset.sum_congr rfl fun c _ => by
        congr 1; exact (LinearMap.ext_iff.mp (D.comm_Ri_C0 c) x).symm
    have hP_comm_E : P.comp D.E_ex = D.E_ex.comp P := by
      ext x
      simp only [P, realCharProj, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply,
        map_smul, map_sum]
      congr 1; refine Finset.sum_congr rfl fun c _ => by
        congr 1; exact (LinearMap.ext_iff.mp (D.comm_E_C0 c) x).symm
    have hP_eq_id : P = LinearMap.id := by
      ext x
      exact D.generated_by_V P hP_comm_C0 hP_comm_LI hP_comm_LJ hP_comm_Ri hP_comm_E hP_fixes_V x
    -- Step 3b: Now `S² = -id` and `S` commutes with `L_i, L_j, R_i, E_ex`, and `4 * r ≤ finrank D.W`!
    have hdimW : 4 * r ≤ Module.finrank ℝ D.W := by
      have hli := D.vBasis_orthonormal.linearIndependent
      simpa using hli.fintype_card_le_finrank
    have hLI2 : ∀ x : D.W, D.leftOps.Iop (D.leftOps.Iop x) = -x := fun x => by
      have := LinearMap.ext_iff.mp D.leftOps.I_sq x; simpa using this
    have hLJ2 : ∀ x : D.W, D.leftOps.Jop (D.leftOps.Jop x) = -x := fun x => by
      have := LinearMap.ext_iff.mp D.leftOps.J_sq x; simpa using this
    have hS2 : ∀ x : D.W, S (S x) = -x := fun x => by
      have h1 : (S.comp S) x = (-P) x := LinearMap.ext_iff.mp hS_sq x
      rw [hP_eq_id] at h1
      simpa using h1
    have hRi2 : ∀ x : D.W, D.R_i (D.R_i x) = -x := fun x => by
      have := LinearMap.ext_iff.mp D.R_i_sq x; simpa using this
    have hE2 : ∀ x : D.W, D.E_ex (D.E_ex x) = -x := fun x => by
      have := LinearMap.ext_iff.mp D.E_ex_sq x; simpa using this
    have hcLIS : ∀ x : D.W, D.leftOps.Iop (S x) = S (D.leftOps.Iop x) := fun x => by
      simp only [S, realCharStruct, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
      congr 1; refine Finset.sum_congr rfl fun c _ => by
        congr 1; exact LinearMap.ext_iff.mp (D.comm_LI_C0 c) x
    have hcLJS : ∀ x : D.W, D.leftOps.Jop (S x) = S (D.leftOps.Jop x) := fun x => by
      simp only [S, realCharStruct, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
      congr 1; refine Finset.sum_congr rfl fun c _ => by
        congr 1; exact LinearMap.ext_iff.mp (D.comm_LJ_C0 c) x
    have hcLIRi : ∀ x : D.W, D.leftOps.Iop (D.R_i x) = D.R_i (D.leftOps.Iop x) :=
      fun x => LinearMap.ext_iff.mp D.comm_LI_Ri x
    have hcRiS : ∀ x : D.W, D.R_i (S x) = S (D.R_i x) := fun x => by
      simp only [S, realCharStruct, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
      congr 1; refine Finset.sum_congr rfl fun c _ => by
        congr 1; exact LinearMap.ext_iff.mp (D.comm_Ri_C0 c) x
    have hcELI : ∀ x : D.W, D.E_ex (D.leftOps.Iop x) = D.leftOps.Iop (D.E_ex x) :=
      fun x => LinearMap.ext_iff.mp D.comm_E_LI x
    have hcES : ∀ x : D.W, D.E_ex (S x) = S (D.E_ex x) := fun x => by
      simp only [S, realCharStruct, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
      congr 1; refine Finset.sum_congr rfl fun c _ => by
        congr 1; exact LinearMap.ext_iff.mp (D.comm_E_C0 c) x
    have haERi : ∀ x : D.W, D.E_ex (D.R_i x) = -D.R_i (D.E_ex x) := fun x => by
      have := LinearMap.ext_iff.mp D.anticomm_E_Ri x; simpa using this
    have hLJI : ∀ x : D.W, D.leftOps.Jop (D.leftOps.Iop x) = -D.leftOps.Iop (D.leftOps.Jop x) := by
      intro x
      have h1 : D.leftOps.Iop (D.leftOps.Jop (D.leftOps.Iop x)) = D.leftOps.Kop (D.leftOps.Iop x) := by
        have := LinearMap.ext_iff.mp D.leftOps.IJ_eq (D.leftOps.Iop x); simpa using this
      have h2 : D.leftOps.Kop (D.leftOps.Iop x) = D.leftOps.Jop x := by
        have := LinearMap.ext_iff.mp D.leftOps.KI_eq x; simpa using this
      calc D.leftOps.Jop (D.leftOps.Iop x)
          = -D.leftOps.Iop (D.leftOps.Iop (D.leftOps.Jop (D.leftOps.Iop x))) := by rw [hLI2, neg_neg]
        _ = -D.leftOps.Iop (D.leftOps.Kop (D.leftOps.Iop x)) := by rw [h1]
        _ = -D.leftOps.Iop (D.leftOps.Jop x) := by rw [h2]
    let T₁ : D.W →ₗ[ℝ] D.W := -D.leftOps.Iop.comp S
    have hT₁_sq : T₁.comp T₁ = LinearMap.id := by
      ext x
      change -(D.leftOps.Iop (S (-(D.leftOps.Iop (S x))))) = x
      rw [map_neg, map_neg, neg_neg, ← hcLIS (S x), hLI2, hS2, neg_neg]
    have hLJ_bij : Function.Bijective D.leftOps.Jop := by
      refine ⟨fun x y h => ?_, fun y => ⟨-D.leftOps.Jop y, by rw [map_neg, hLJ2, neg_neg]⟩⟩
      have := congr_arg D.leftOps.Jop h; rw [hLJ2, hLJ2] at this; exact neg_inj.mp this
    have hT₁_anti : D.leftOps.Jop.comp T₁ = -(T₁.comp D.leftOps.Jop) := by
      ext x
      change D.leftOps.Jop (-(D.leftOps.Iop (S x))) = -(-(D.leftOps.Iop (S (D.leftOps.Jop x))))
      rw [map_neg, hLJI, neg_neg, neg_neg, hcLJS]
    let W₁ : Submodule ℝ D.W := LinearMap.ker (T₁ - LinearMap.id)
    have hW₁_dim : 2 * Module.finrank ℝ W₁ = Module.finrank ℝ D.W :=
      involution_pos_eigenspace_dim T₁ D.leftOps.Jop hT₁_sq hLJ_bij hT₁_anti
    let T₂ : D.W →ₗ[ℝ] D.W := -D.R_i.comp S
    have hT₂_pres : ∀ x : D.W, x ∈ W₁ → T₂ x ∈ W₁ := by
      intro x hx
      have hx1 : -D.leftOps.Iop (S x) = x := sub_eq_zero.mp hx
      change -(D.leftOps.Iop (S (-(D.R_i (S x))))) - (-(D.R_i (S x))) = 0
      have hcomm : D.leftOps.Iop (S (D.R_i (S x))) = D.R_i (S (D.leftOps.Iop (S x))) := by
        calc D.leftOps.Iop (S (D.R_i (S x)))
            = D.leftOps.Iop (D.R_i (S (S x))) := by rw [← hcRiS]
          _ = D.R_i (D.leftOps.Iop (S (S x))) := by rw [hcLIRi]
          _ = D.R_i (S (D.leftOps.Iop (S x))) := by rw [hcLIS]
      rw [map_neg, map_neg, neg_neg, hcomm]
      calc D.R_i (S (D.leftOps.Iop (S x))) - -(D.R_i (S x))
          = D.R_i (S (D.leftOps.Iop (S x))) + D.R_i (S (-D.leftOps.Iop (S x))) := by
              rw [hx1, sub_neg_eq_add]
        _ = 0 := by rw [map_neg, map_neg]; abel
    have hE_pres : ∀ x : D.W, x ∈ W₁ → D.E_ex x ∈ W₁ := by
      intro x hx
      have hx1 : -D.leftOps.Iop (S x) = x := sub_eq_zero.mp hx
      change -(D.leftOps.Iop (S (D.E_ex x))) - D.E_ex x = 0
      rw [← hcES, ← hcELI, ← map_neg, hx1, sub_self]
    let T₂' : W₁ →ₗ[ℝ] W₁ :=
      { toFun := fun x => ⟨T₂ x.1, hT₂_pres x.1 x.2⟩
        map_add' := fun _ _ => Subtype.ext (map_add T₂ _ _)
        map_smul' := fun _ _ => Subtype.ext (map_smul T₂ _ _) }
    let E' : W₁ →ₗ[ℝ] W₁ :=
      { toFun := fun x => ⟨D.E_ex x.1, hE_pres x.1 x.2⟩
        map_add' := fun _ _ => Subtype.ext (map_add D.E_ex _ _)
        map_smul' := fun _ _ => Subtype.ext (map_smul D.E_ex _ _) }
    have hT₂'_sq : T₂'.comp T₂' = LinearMap.id := by
      ext x
      change -(D.R_i (S (-(D.R_i (S x.1))))) = x.1
      rw [map_neg, map_neg, neg_neg, ← hcRiS (S x.1), hRi2, hS2, neg_neg]
    have hE'_bij : Function.Bijective E' := by
      refine ⟨fun x y h => Subtype.ext ?_, fun y => ⟨⟨-D.E_ex y.1, Submodule.neg_mem _ (hE_pres y.1 y.2)⟩,
        Subtype.ext (by change D.E_ex (-D.E_ex y.1) = y.1; rw [map_neg, hE2, neg_neg])⟩⟩
      have h1 : D.E_ex x.1 = D.E_ex y.1 := congr_arg Subtype.val h
      have := congr_arg D.E_ex h1; rw [hE2, hE2] at this; exact neg_inj.mp this
    have hT₂'_anti : E'.comp T₂' = -(T₂'.comp E') := by
      ext x
      change D.E_ex (-D.R_i (S x.1)) = -(-D.R_i (S (D.E_ex x.1)))
      rw [map_neg, haERi, neg_neg, neg_neg, hcES]
    let Upos : Submodule ℝ W₁ := LinearMap.ker (T₂' - LinearMap.id)
    have hUpos_dim : 2 * Module.finrank ℝ Upos = Module.finrank ℝ W₁ :=
      involution_pos_eigenspace_dim T₂' E' hT₂'_sq hE'_bij hT₂'_anti
    have hr_le : r ≤ Module.finrank ℝ Upos := by omega
    obtain ⟨v, hv⟩ := exists_orthonormal_fin (U := Upos) r hr_le
    refine ⟨⟨⟨fun i => (v i).1.1, ?_⟩, fun m => ?_, fun m => ?_⟩⟩
    · rw [orthonormal_iff_ite] at hv ⊢; exact hv
    · have h1 : -D.leftOps.Iop (S (v m).1.1) = (v m).1.1 := sub_eq_zero.mp (v m).1.2
      calc S (v m).1.1 = -D.leftOps.Iop (D.leftOps.Iop (S (v m).1.1)) := by rw [hLI2, neg_neg]
        _ = D.leftOps.Iop (-D.leftOps.Iop (S (v m).1.1)) := by rw [map_neg]
        _ = D.leftOps.Iop (v m).1.1 := by rw [h1]
    · have h1 : -D.leftOps.Iop (S (v m).1.1) = (v m).1.1 := sub_eq_zero.mp (v m).1.2
      have hS_eq : S (v m).1.1 = D.leftOps.Iop (v m).1.1 := by
        calc S (v m).1.1 = -D.leftOps.Iop (D.leftOps.Iop (S (v m).1.1)) := by rw [hLI2, neg_neg]
          _ = D.leftOps.Iop (-D.leftOps.Iop (S (v m).1.1)) := by rw [map_neg]
          _ = D.leftOps.Iop (v m).1.1 := by rw [h1]
      have h2 : -D.R_i (S (v m).1.1) = (v m).1.1 := by
        have hsub : T₂ (v m).1.1 - (v m).1.1 = 0 := congr_arg Subtype.val (v m).2
        exact sub_eq_zero.mp hsub
      calc D.R_i (v m).1.1 = -D.R_i (S (S (v m).1.1)) := by rw [hS2, map_neg, neg_neg]
        _ = S (-D.R_i (S (v m).1.1)) := by rw [hcRiS, map_neg]
        _ = S (v m).1.1 := by rw [h2]
        _ = D.leftOps.Iop (v m).1.1 := hS_eq

/-- **Proposition 3.1(ii):** Nonreal character direction extraction from `CharBlockSpace χ rChi`. -/
theorem prop_3_1_char_directions_proof {H : Type*} [Group H] [Fintype H]
    (χ : H →* ℂˣ) (rChi : ℕ) (D : CharBlockSpace χ rChi) :
    Nonempty (CharDirections χ D.W D.leftOps D.rightOps D.actH rChi) := by
  set P := realCharProj (fun a => D.actH a) χ
  set S := realCharStruct (fun a => D.actH a) χ
  obtain ⟨hP_idem, hP_sa, hS_sq, hS_skew, hactP⟩ :=
    realCharProj_struct_props D.actH D.actH_orth χ D.h_nonreal
  obtain ⟨hre2, _, _⟩ := nonreal_char_trig_sums χ D.h_nonreal
  have hHne : (Fintype.card H : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := H)
  have htraceP : ∑ ℓ : Fin (8 * rChi), ⟪P (D.vBasis ℓ), D.vBasis ℓ⟫ = (8 * rChi : ℝ) := by
    have hterm : ∀ ℓ : Fin (8 * rChi),
        ⟪P (D.vBasis ℓ), D.vBasis ℓ⟫ =
          (2 / (Fintype.card H : ℝ)) *
            ∑ a : H, (χ a : ℂ).re * ⟪D.actH a (D.vBasis ℓ), D.vBasis ℓ⟫ := by
      intro ℓ
      simp only [P, realCharProj, LinearMap.smul_apply, LinearMap.sum_apply, real_inner_smul_left,
        sum_inner]
    simp_rw [hterm, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, D.compressed_trace]
    have hcalc : (∑ a : H, (χ a : ℂ).re * ((8 * rChi : ℝ) * (χ a : ℂ).re)) =
        (8 * rChi : ℝ) * ((Fintype.card H : ℝ) / 2) := by
      calc (∑ a : H, (χ a : ℂ).re * ((8 * rChi : ℝ) * (χ a : ℂ).re))
          = (8 * rChi : ℝ) * ∑ a : H, (χ a : ℂ).re ^ 2 := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
        _ = (8 * rChi : ℝ) * ((Fintype.card H : ℝ) / 2) := by rw [hre2]
    rw [hcalc]
    field_simp [hHne]
  have hP_fixes_V : ∀ ℓ : Fin (8 * rChi), P (D.vBasis ℓ) = D.vBasis ℓ :=
    compressed_trace_proj_fixes_subspace_proof P hP_idem hP_sa D.vBasis D.vBasis_orthonormal
      (by simpa [Nat.cast_mul] using htraceP)
  have hP_comm_H : ∀ b : H, P.comp (D.actH b) = (D.actH b).comp P := by
    intro b
    ext x
    simp only [P, realCharProj, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply,
      map_smul, map_sum]
    congr 1
    let e : H ≃ H :=
      { toFun := fun a => b⁻¹ * a * b
        invFun := fun a => b * a * b⁻¹
        left_inv := fun a => by group
        right_inv := fun a => by group }
    refine Fintype.sum_equiv e _ _ fun a => ?_
    have hconj_chi : χ (b⁻¹ * a * b) = χ a := by
      simp [map_mul, mul_comm, mul_assoc]
    have hmul : D.actH a (D.actH b x) = D.actH b (D.actH (b⁻¹ * a * b) x) := by
      rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul]
      congr 2; group
    simp only [e, Equiv.coe_fn_mk, hconj_chi, hmul]
  have hP_comm_L :
      P.comp D.leftOps.Iop = D.leftOps.Iop.comp P ∧
      P.comp D.leftOps.Jop = D.leftOps.Jop.comp P ∧
      P.comp D.leftOps.Kop = D.leftOps.Kop.comp P := by
    refine ⟨?_, ?_, ?_⟩ <;>
      · ext x
        simp only [P, realCharProj, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply,
          map_smul, map_sum]
        congr 1
        refine Finset.sum_congr rfl fun a _ => ?_
        congr 1
        have hc := D.comm_left_H a
        first
        | exact (LinearMap.ext_iff.mp hc.1 x).symm
        | exact (LinearMap.ext_iff.mp hc.2.1 x).symm
        | exact (LinearMap.ext_iff.mp hc.2.2 x).symm
  have hP_comm_R :
      P.comp D.rightOps.Iop = D.rightOps.Iop.comp P ∧
      P.comp D.rightOps.Jop = D.rightOps.Jop.comp P ∧
      P.comp D.rightOps.Kop = D.rightOps.Kop.comp P := by
    refine ⟨?_, ?_, ?_⟩ <;>
      · ext x
        simp only [P, realCharProj, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply,
          map_smul, map_sum]
        congr 1
        refine Finset.sum_congr rfl fun a _ => ?_
        congr 1
        have hc := D.comm_right_H a
        first
        | exact (LinearMap.ext_iff.mp hc.1 x).symm
        | exact (LinearMap.ext_iff.mp hc.2.1 x).symm
        | exact (LinearMap.ext_iff.mp hc.2.2 x).symm
  have hP_eq_id : P = LinearMap.id := by
    ext x
    exact D.generated_by_V P hP_comm_H hP_comm_L hP_comm_R hP_fixes_V x
  have hdimW : 8 * rChi ≤ Module.finrank ℝ D.W := by
    have hli := D.vBasis_orthonormal.linearIndependent
    simpa using hli.fintype_card_le_finrank
  obtain ⟨hdimU₁, hU₁_equiv⟩ := quat_bimodule_centralizer_dim D.leftOps D.rightOps
    D.comm_II D.comm_IJ D.comm_JI D.comm_JJ
  set U₁ : Submodule ℝ D.W :=
    LinearMap.ker ((-D.leftOps.Iop.comp D.rightOps.Iop) - LinearMap.id) ⊓
    LinearMap.ker ((-D.leftOps.Jop.comp D.rightOps.Jop) - LinearMap.id)
  have hdimU₁_ge : 2 * rChi ≤ Module.finrank ℝ U₁ := by omega
  have hS_comm_L :
      S.comp D.leftOps.Iop = D.leftOps.Iop.comp S ∧
      S.comp D.leftOps.Jop = D.leftOps.Jop.comp S := by
    refine ⟨?_, ?_⟩ <;>
      · ext x
        simp only [S, realCharStruct, LinearMap.comp_apply, LinearMap.smul_apply,
          LinearMap.sum_apply, map_smul, map_sum]
        congr 1
        refine Finset.sum_congr rfl fun a _ => ?_
        congr 1
        have hc := D.comm_left_H a
        first
        | exact (LinearMap.ext_iff.mp hc.1 x).symm
        | exact (LinearMap.ext_iff.mp hc.2.1 x).symm
  have hS_comm_R :
      S.comp D.rightOps.Iop = D.rightOps.Iop.comp S ∧
      S.comp D.rightOps.Jop = D.rightOps.Jop.comp S := by
    refine ⟨?_, ?_⟩ <;>
      · ext x
        simp only [S, realCharStruct, LinearMap.comp_apply, LinearMap.smul_apply,
          LinearMap.sum_apply, map_smul, map_sum]
        congr 1
        refine Finset.sum_congr rfl fun a _ => ?_
        congr 1
        have hc := D.comm_right_H a
        first
        | exact (LinearMap.ext_iff.mp hc.1 x).symm
        | exact (LinearMap.ext_iff.mp hc.2.1 x).symm
  have hS_pres : ∀ x : D.W, x ∈ U₁ → S x ∈ U₁ := by
    intro x hx
    refine ⟨?_, ?_⟩
    · have h1 : -D.leftOps.Iop (D.rightOps.Iop x) = x := sub_eq_zero.mp hx.1
      change -(D.leftOps.Iop (D.rightOps.Iop (S x))) - S x = 0
      have hcomm1 : D.leftOps.Iop (D.rightOps.Iop (S x)) = S (D.leftOps.Iop (D.rightOps.Iop x)) := by
        have hr1 : S (D.rightOps.Iop x) = D.rightOps.Iop (S x) :=
          LinearMap.ext_iff.mp hS_comm_R.1 x
        have hl1 : S (D.leftOps.Iop (D.rightOps.Iop x)) = D.leftOps.Iop (S (D.rightOps.Iop x)) :=
          LinearMap.ext_iff.mp hS_comm_L.1 (D.rightOps.Iop x)
        rw [← hr1, ← hl1]
      rw [hcomm1, ← map_neg, h1, sub_self]
    · have h2 : -D.leftOps.Jop (D.rightOps.Jop x) = x := sub_eq_zero.mp hx.2
      change -(D.leftOps.Jop (D.rightOps.Jop (S x))) - S x = 0
      have hcomm2 : D.leftOps.Jop (D.rightOps.Jop (S x)) = S (D.leftOps.Jop (D.rightOps.Jop x)) := by
        have hr2 : S (D.rightOps.Jop x) = D.rightOps.Jop (S x) :=
          LinearMap.ext_iff.mp hS_comm_R.2 x
        have hl2 : S (D.leftOps.Jop (D.rightOps.Jop x)) = D.leftOps.Jop (S (D.rightOps.Jop x)) :=
          LinearMap.ext_iff.mp hS_comm_L.2 (D.rightOps.Jop x)
        rw [← hr2, ← hl2]
      rw [hcomm2, ← map_neg, h2, sub_self]
  let S₁ : U₁ →ₗ[ℝ] U₁ :=
    { toFun := fun x => ⟨S x.1, hS_pres x.1 x.2⟩
      map_add' := fun _ _ => Subtype.ext (map_add S _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul S _ _) }
  have hS₁_sq : S₁.comp S₁ = -LinearMap.id := by
    ext x
    have h1 : (S.comp S) x.1 = (-P) x.1 := LinearMap.ext_iff.mp hS_sq x.1
    rw [hP_eq_id] at h1
    simpa [S₁] using h1
  have hS₁_skew : ∀ x y : U₁, ⟪S₁ x, y⟫ = -⟪x, S₁ y⟫ := fun x y => hS_skew x.1 y.1
  obtain ⟨xi, hxi_orth, hxi_S⟩ := exists_complex_orthonormal_fin rChi S₁ hS₁_sq hS₁_skew hdimU₁_ge
  refine ⟨⟨fun i => (xi i).1, fun m q => hU₁_equiv (xi m).1 (xi m).2 q, fun i j a a' => ?_⟩⟩
  have hadj : ⟪D.actH a (xi i).1, D.actH a' (xi j).1⟫ =
      ⟪D.actH (a'⁻¹ * a) (xi i).1, (xi j).1⟫ := by
    have h1 := D.actH_orth a'⁻¹ (D.actH a (xi i).1) (D.actH a' (xi j).1)
    rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul,
      inv_mul_cancel, map_one, Module.End.one_apply] at h1
    exact h1.symm
  rw [hadj]
  have hact_formula : ∀ b : H, D.actH b (xi i).1 =
      ((χ b : ℂ).re) • (xi i).1 + ((χ b : ℂ).im) • S (xi i).1 := by
    intro b
    have h1 : ((D.actH b).comp P) (xi i).1 =
        (((χ b : ℂ).re) • P + ((χ b : ℂ).im) • S) (xi i).1 :=
      LinearMap.ext_iff.mp (hactP b) (xi i).1
    rw [hP_eq_id] at h1
    simpa using h1
  rw [hact_formula (a'⁻¹ * a), inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hcomm_chi : χ (a'⁻¹ * a) = χ (a * a'⁻¹) := by simp [map_mul, mul_comm]
  rw [hcomm_chi]
  change (χ (a * a'⁻¹) : ℂ).re * ⟪xi i, xi j⟫ + (χ (a * a'⁻¹) : ℂ).im * ⟪S₁ (xi i), xi j⟫ = _
  rw [hxi_orth i j, hxi_S i j, mul_zero, add_zero]
  split_ifs <;> simp

end BSDRankCM
