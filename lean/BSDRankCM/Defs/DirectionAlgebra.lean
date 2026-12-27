-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.Quaternion
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Basic.Complex.Basic

@[expose] public section

namespace BSDRankCM

open scoped BigOperators RealInnerProductSpace

/-! ### Section 3.1: Scaled extension by zero & finite Fourier energy -/

/-- Scaled extension by zero `I_U f = [K : U] · 1_U · f` on a finite group `K`. -/
noncomputable def scaledExt {K : Type*} [Group K] [Fintype K]
    (U : Subgroup K) [DecidablePred (· ∈ U)] (f : U → ℝ) (k : K) : ℝ :=
  if hk : k ∈ U then (U.index : ℝ) * f ⟨k, hk⟩ else 0

/-- Haar-normalized convolution `(f * g)(x) = |K|⁻¹ ∑_{y ∈ K} f(y) g(y⁻¹ x)` on a finite group. -/
noncomputable def finConv {K : Type*} [Group K] [Fintype K] (f g : K → ℝ) (x : K) : ℝ :=
  ((Fintype.card K : ℝ))⁻¹ * ∑ y : K, f y * g (y⁻¹ * x)

/-- Group involution `f*(x) = f(x⁻¹)`. -/
def finInvol {K : Type*} [Group K] (f : K → ℝ) (x : K) : ℝ := f x⁻¹

/-- Right translation `(R_k f)(x) = f(x k⁻¹)`. -/
def rightTrans {K : Type*} [Group K] (k : K) (f : K → ℝ) (x : K) : ℝ := f (x * k⁻¹)

/-- Standard real inner product on `ℍ = Quaternion ℝ`: `⟨z, w⟩ = Re(z̄ w)`. -/
def quatInner (z w : Quaternion ℝ) : ℝ := (star z * w).re

/-- Hermitian squared norm of a complexified quaternion vector `v : Fin 4 → ℂ`. -/
noncomputable def c4NormSq (v : Fin 4 → ℂ) : ℝ :=
  ∑ i : Fin 4, ‖v i‖ ^ 2

/-- Coordinates of a quaternion as `Fin 4 → ℝ`. -/
def quatCoords (q : Quaternion ℝ) : Fin 4 → ℝ
  | 0 => q.re
  | 1 => q.imI
  | 2 => q.imJ
  | 3 => q.imK

/-- Fourier coefficient `∑_{a ∈ H} ψ(a) q_a ∈ ℂ⁴` of a quaternion-valued array `q : H → ℍ`. -/
noncomputable def quatFourier {H : Type*} [Group H] [Fintype H]
    (q : H → Quaternion ℝ) (ψ : H →* ℂˣ) : Fin 4 → ℂ :=
  fun i => ∑ a : H, (ψ a : ℂ) * (quatCoords (q a) i : ℂ)

/-! ### Sections 3.2–3.3: Quaternion-matrix embedding `ι : ℍ → M_2(ℂ)` & character block -/

/-- Canonical `ℝ`-`⋆`-algebra embedding `ι : ℍ → M_2(ℂ)`:
`ι((a + bi) + (c + di)j) = !![a + bi, c + di; -c + di, a - bi]`. -/
def quatToMat2 (q : Quaternion ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![⟨q.re, q.imI⟩, ⟨q.imJ, q.imK⟩;
     ⟨-q.imJ, q.imK⟩, ⟨q.re, -q.imI⟩]

/-- Normalized trace `τ(X) = tr(X) / 2` on `M_2(ℂ)`. -/
noncomputable def normTrace2 (X : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  (Matrix.trace X) / 2

/-- Real character-pair idempotent operator `P_χ = (2 / |H|) ∑_{a ∈ H} Re(χ a) · act(a)`
for a nonreal character `χ : H →* ℂˣ` (`χ² ≠ 1`). -/
noncomputable def realCharProj {H W : Type*} [Group H] [Fintype H]
    [AddCommGroup W] [Module ℝ W]
    (act : H → W →ₗ[ℝ] W) (χ : H →* ℂˣ) : W →ₗ[ℝ] W :=
  (2 / (Fintype.card H : ℝ)) • ∑ a : H, ((χ a : ℂ).re) • act a

/-- Explicit skew-adjoint complex structure `S_χ = (2 / |H|) ∑_{a ∈ H} Im(χ a) · act(a)`
associated to a nonreal character `χ : H →* ℂˣ`. -/
noncomputable def realCharStruct {H W : Type*} [Group H] [Fintype H]
    [AddCommGroup W] [Module ℝ W]
    (act : H → W →ₗ[ℝ] W) (χ : H →* ℂˣ) : W →ₗ[ℝ] W :=
  (2 / (Fintype.card H : ℝ)) • ∑ a : H, ((χ a : ℂ).im) • act a

/-! ### Section 3.4: Chandler §§7.3–7.6 Direction Realization Spaces (Inputs to Prop 3.1) -/

/-- Orthogonal isometric action of `ℍ` on a real inner product space `W`, specified by
skew-adjoint unitary generators `Iop, Jop, Kop` satisfying quaternion relations.
For left action (`isRight = false`): `I J = K`; for right action (`isRight = true`): `I J = -K`
(since right multiplication is an anti-homomorphism `R_i (R_j x) = (x j) i = x (j i) = -x k`). -/
structure QuatActionOps (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (isRight : Bool) where
  Iop : W →ₗ[ℝ] W
  Jop : W →ₗ[ℝ] W
  Kop : W →ₗ[ℝ] W
  I_sq : Iop.comp Iop = -LinearMap.id
  J_sq : Jop.comp Jop = -LinearMap.id
  K_sq : Kop.comp Kop = -LinearMap.id
  IJ_eq : Iop.comp Jop = if isRight then -Kop else Kop
  JK_eq : Jop.comp Kop = if isRight then -Iop else Iop
  KI_eq : Kop.comp Iop = if isRight then -Jop else Jop
  I_skew : ∀ x y : W, ⟪Iop x, y⟫ = -⟪x, Iop y⟫
  J_skew : ∀ x y : W, ⟪Jop x, y⟫ = -⟪x, Jop y⟫
  K_skew : ∀ x y : W, ⟪Kop x, y⟫ = -⟪x, Kop y⟫

/-- Apply a quaternion `q = a + b i + c j + d k` via `QuatActionOps`. -/
def QuatActionOps.apply {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {isRight : Bool} (ops : QuatActionOps W isRight) (q : Quaternion ℝ) : W →ₗ[ℝ] W :=
  q.re • LinearMap.id + q.imI • ops.Iop + q.imJ • ops.Jop + q.imK • ops.Kop

/-- **Case 1 (`d = 4`, non-CM field & nonsplit CM):** Output of Chandler §§7.3–7.6 on `W_J`:
finite-dimensional real inner product space with commuting left and right isometric `ℍ`-actions
and dimension at least `4 * r`. (Does NOT assume the extracted axes `ξᵢ`!) -/
structure QuatBimoduleSpace (r : ℕ) where
  W : Type
  [instNorm : NormedAddCommGroup W]
  [instInner : InnerProductSpace ℝ W]
  [instFin : FiniteDimensional ℝ W]
  leftOps : QuatActionOps W false
  rightOps : QuatActionOps W true
  comm_II : leftOps.Iop.comp rightOps.Iop = rightOps.Iop.comp leftOps.Iop
  comm_IJ : leftOps.Iop.comp rightOps.Jop = rightOps.Jop.comp leftOps.Iop
  comm_IK : leftOps.Iop.comp rightOps.Kop = rightOps.Kop.comp leftOps.Iop
  comm_JI : leftOps.Jop.comp rightOps.Iop = rightOps.Iop.comp leftOps.Jop
  comm_JJ : leftOps.Jop.comp rightOps.Jop = rightOps.Jop.comp leftOps.Jop
  comm_JK : leftOps.Jop.comp rightOps.Kop = rightOps.Kop.comp leftOps.Jop
  comm_KI : leftOps.Kop.comp rightOps.Iop = rightOps.Iop.comp leftOps.Kop
  comm_KJ : leftOps.Kop.comp rightOps.Jop = rightOps.Jop.comp leftOps.Kop
  comm_KK : leftOps.Kop.comp rightOps.Kop = rightOps.Kop.comp leftOps.Kop
  dim_ge : 4 * r ≤ Module.finrank ℝ W

attribute [instance] QuatBimoduleSpace.instNorm QuatBimoduleSpace.instInner QuatBimoduleSpace.instFin

/-- **Case 2 (`d = 2, Δ = 1`, split CM common entry):** Output of Chandler §§7.3–7.6 on `W_0`:
`m₀ = 2 * r` (`r` even), left `ℍ`-action and commuting right circle generator `R_i`. -/
structure SplitCMCommonEntrySpace (r : ℕ) where
  W : Type
  [instNorm : NormedAddCommGroup W]
  [instInner : InnerProductSpace ℝ W]
  [instFin : FiniteDimensional ℝ W]
  leftOps : QuatActionOps W false
  R_i : W →ₗ[ℝ] W
  R_i_sq : R_i.comp R_i = -LinearMap.id
  R_i_skew : ∀ x y : W, ⟪R_i x, y⟫ = -⟪x, R_i y⟫
  comm_LI : leftOps.Iop.comp R_i = R_i.comp leftOps.Iop
  comm_LJ : leftOps.Jop.comp R_i = R_i.comp leftOps.Jop
  dim_ge : 2 * r ≤ Module.finrank ℝ W

attribute [instance] SplitCMCommonEntrySpace.instNorm SplitCMCommonEntrySpace.instInner
  SplitCMCommonEntrySpace.instFin

/-- **Case 3 (`d = 2, Δ ≠ 1`, split CM matrix block):** Output of Chandler §§7.3–7.6 on `W_0`:
`m₀ = 4 * r`, left `ℍ`-action, central orthogonal action of the finite scalar group
`C_0 = {η : η² ∈ Δ}` with nonreal natural character `η` (`η² ≠ 1`) satisfying the compressed
trace equation `(3.3)` on an orthonormal basis `vBasis` of `V` (dim `4 * r`), right `diag(i, -i)`
generator `R_i`, and right exchange `E_ex` squaring to `-I` (matching the raw frame exchange
in the manuscript) that reverses `R_i` and commutes with `L_i` and `C_0`.
Does NOT assume the complex structure `S` or the extracted axes `ξᵢ`: Proposition 3.1(i)
CONSTRUCTS `S = realCharStruct actC0 eta`, proves `P_{C_0} = id`, and extracts `r` axes! -/
structure SplitCMMatrixSpace (r : ℕ) where
  W : Type
  [instNorm : NormedAddCommGroup W]
  [instInner : InnerProductSpace ℝ W]
  [instFin : FiniteDimensional ℝ W]
  C0 : Type
  [instGroupC0 : Group C0]
  [instFintypeC0 : Fintype C0]
  eta : C0 →* ℂˣ
  heta_nonreal : eta * eta ≠ 1
  leftOps : QuatActionOps W false
  actC0 : C0 →* (W →ₗ[ℝ] W)
  actC0_orth : ∀ (c : C0) (x y : W), ⟪actC0 c x, actC0 c y⟫ = ⟪x, y⟫
  R_i : W →ₗ[ℝ] W
  R_i_sq : R_i.comp R_i = -LinearMap.id
  R_i_skew : ∀ x y : W, ⟪R_i x, y⟫ = -⟪x, R_i y⟫
  /-- Raw frame exchange on the pair of embeddings squares to `-I` and is isometric. -/
  E_ex : W →ₗ[ℝ] W
  E_ex_sq : E_ex.comp E_ex = -LinearMap.id
  E_ex_isom : ∀ x y : W, ⟪E_ex x, E_ex y⟫ = ⟪x, y⟫
  comm_LI_C0 : ∀ c : C0, leftOps.Iop.comp (actC0 c) = (actC0 c).comp leftOps.Iop
  comm_LJ_C0 : ∀ c : C0, leftOps.Jop.comp (actC0 c) = (actC0 c).comp leftOps.Jop
  comm_LI_Ri : leftOps.Iop.comp R_i = R_i.comp leftOps.Iop
  comm_LJ_Ri : leftOps.Jop.comp R_i = R_i.comp leftOps.Jop
  comm_Ri_C0 : ∀ c : C0, R_i.comp (actC0 c) = (actC0 c).comp R_i
  comm_E_LI : E_ex.comp leftOps.Iop = leftOps.Iop.comp E_ex
  comm_E_C0 : ∀ c : C0, E_ex.comp (actC0 c) = (actC0 c).comp E_ex
  anticomm_E_Ri : E_ex.comp R_i = -(R_i.comp E_ex)
  /-- Orthonormal basis of the initial Chandler space `V ≤ W_0` of dimension `4 * r`. -/
  vBasis : Fin (4 * r) → W
  vBasis_orthonormal : Orthonormal ℝ vBasis
  /-- Compressed trace identity `(3.3)` on `V` for the scalar group `C_0`. -/
  compressed_trace : ∀ c : C0,
    ∑ ℓ : Fin (4 * r), ⟪actC0 c (vBasis ℓ), vBasis ℓ⟫ = (4 * r : ℝ) * (eta c : ℂ).re
  /-- `W_0 = ℍ(V · K_0)` generation: any operator commuting with `L_i, L_j, R_i, E_ex, C_0`
  that fixes every `vBasis ℓ` fixes all of `W_0`. -/
  generated_by_V : ∀ T : W →ₗ[ℝ] W,
    (∀ c : C0, T.comp (actC0 c) = (actC0 c).comp T) →
    T.comp leftOps.Iop = leftOps.Iop.comp T →
    T.comp leftOps.Jop = leftOps.Jop.comp T →
    T.comp R_i = R_i.comp T →
    T.comp E_ex = E_ex.comp T →
    (∀ ℓ : Fin (4 * r), T (vBasis ℓ) = vBasis ℓ) →
    ∀ x : W, T x = x

attribute [instance] SplitCMMatrixSpace.instNorm SplitCMMatrixSpace.instInner
  SplitCMMatrixSpace.instFin SplitCMMatrixSpace.instGroupC0 SplitCMMatrixSpace.instFintypeC0

/-- **Case 4 (`e ℍ[H]`, nonreal character `χ² ≠ 1`):** Output of Chandler §§7.3–7.6 on `W_J`:
finite-dimensional real inner product space with commuting left `ℍ`, right `ℍ`, and orthogonal
right `H`-action, plus subspace `V ≤ W` with orthonormal basis `v` of size `m₀ = 8 * r_χ`
satisfying the compressed trace equation `(3.3)` (`eq:compressed`) and `W = ℍ(V·J)` generation
(captured via `P_χ` fixing `W` once it fixes `V`, since `P_χ` commutes with left `ℍ`, right `ℍ`,
and right `H`). Does NOT assume `S_χ` or the extracted axes `ξᵢ`! -/
structure CharBlockSpace {H : Type*} [Group H] [Fintype H] (χ : H →* ℂˣ) (rChi : ℕ) where
  W : Type
  [instNorm : NormedAddCommGroup W]
  [instInner : InnerProductSpace ℝ W]
  [instFin : FiniteDimensional ℝ W]
  h_nonreal : χ * χ ≠ 1
  leftOps : QuatActionOps W false
  rightOps : QuatActionOps W true
  comm_II : leftOps.Iop.comp rightOps.Iop = rightOps.Iop.comp leftOps.Iop
  comm_IJ : leftOps.Iop.comp rightOps.Jop = rightOps.Jop.comp leftOps.Iop
  comm_IK : leftOps.Iop.comp rightOps.Kop = rightOps.Kop.comp leftOps.Iop
  comm_JI : leftOps.Jop.comp rightOps.Iop = rightOps.Iop.comp leftOps.Jop
  comm_JJ : leftOps.Jop.comp rightOps.Jop = rightOps.Jop.comp leftOps.Jop
  comm_JK : leftOps.Jop.comp rightOps.Kop = rightOps.Kop.comp leftOps.Jop
  comm_KI : leftOps.Kop.comp rightOps.Iop = rightOps.Iop.comp leftOps.Kop
  comm_KJ : leftOps.Kop.comp rightOps.Jop = rightOps.Jop.comp leftOps.Kop
  comm_KK : leftOps.Kop.comp rightOps.Kop = rightOps.Kop.comp leftOps.Kop
  /-- Orthogonal right action of the cyclic group `H` on `W`. -/
  actH : H →* (W →ₗ[ℝ] W)
  actH_orth : ∀ (a : H) (x y : W), ⟪actH a x, actH a y⟫ = ⟪x, y⟫
  comm_left_H : ∀ (a : H),
    leftOps.Iop.comp (actH a) = (actH a).comp leftOps.Iop ∧
    leftOps.Jop.comp (actH a) = (actH a).comp leftOps.Jop ∧
    leftOps.Kop.comp (actH a) = (actH a).comp leftOps.Kop
  comm_right_H : ∀ (a : H),
    rightOps.Iop.comp (actH a) = (actH a).comp rightOps.Iop ∧
    rightOps.Jop.comp (actH a) = (actH a).comp rightOps.Jop ∧
    rightOps.Kop.comp (actH a) = (actH a).comp rightOps.Kop
  /-- Orthonormal basis of the Chandler initial space `V ≤ W` of dimension `8 * r_χ`. -/
  vBasis : Fin (8 * rChi) → W
  vBasis_orthonormal : Orthonormal ℝ vBasis
  /-- Compressed trace identity `eq:compressed` on `V`:
  `∑ ℓ, ⟨actH a (v_ℓ), v_ℓ⟩ = (8 * r_χ) * Re(χ a)`. -/
  compressed_trace : ∀ a : H,
    ∑ ℓ : Fin (8 * rChi), ⟪actH a (vBasis ℓ), vBasis ℓ⟫ =
      (8 * rChi : ℝ) * (χ a : ℂ).re
  /-- `W = ℍ(V · J)` generation: any operator commuting with left `ℍ`, right `ℍ`, and right `H`
  that fixes every `vBasis ℓ` fixes all of `W`. -/
  generated_by_V : ∀ T : W →ₗ[ℝ] W,
    (∀ a : H, T.comp (actH a) = (actH a).comp T) →
    (T.comp leftOps.Iop = leftOps.Iop.comp T ∧
     T.comp leftOps.Jop = leftOps.Jop.comp T ∧
     T.comp leftOps.Kop = leftOps.Kop.comp T) →
    (T.comp rightOps.Iop = rightOps.Iop.comp T ∧
     T.comp rightOps.Jop = rightOps.Jop.comp T ∧
     T.comp rightOps.Kop = rightOps.Kop.comp T) →
    (∀ ℓ : Fin (8 * rChi), T (vBasis ℓ) = vBasis ℓ) →
    ∀ x : W, T x = x

attribute [instance] CharBlockSpace.instNorm CharBlockSpace.instInner CharBlockSpace.instFin

/-- Extracted field directions (Conclusion of Proposition 3.1(i)):
`r` real orthonormal vectors in `W` on which the relevant subgroup `J` (or `U(1) ⊂ J`) acts
by left multiplication via `γ`. -/
structure FieldDirections (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (leftOps : QuatActionOps W false) (r : ℕ) where
  xi : Fin r → W
  orthonormal : Orthonormal ℝ xi

/-- Full quaternionic field directions (`d = 4`): `r` real orthonormal vectors with
`rightOps.apply q (xi m) = leftOps.apply q (xi m)` for every `q ∈ ℍ`. -/
structure QuatFieldDirections (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (leftOps : QuatActionOps W false) (rightOps : QuatActionOps W true) (r : ℕ)
    extends FieldDirections W leftOps r where
  quat_equiv : ∀ (m : Fin r) (q : Quaternion ℝ),
    rightOps.apply q (xi m) = leftOps.apply q (xi m)

/-- Split-CM common-entry field directions (`d = 2, Δ = 1`): `r` real orthonormal vectors with
`R_i (xi m) = leftOps.Iop (xi m)`. -/
structure CircleFieldDirections (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (leftOps : QuatActionOps W false) (R_i : W →ₗ[ℝ] W) (r : ℕ)
    extends FieldDirections W leftOps r where
  circle_equiv : ∀ m : Fin r, R_i (xi m) = leftOps.Iop (xi m)

/-- Split-CM matrix-block field directions (`d = 2, Δ ≠ 1`): `r` real orthonormal vectors in the
simultaneous `+1` eigenspace of `-L_i S` and `-R_i S`, so both `S` and `R_i` agree with `L_i`
(hence every diagonal `η · diag(z, z̄)` acts by its first entry `η z` on the left). -/
structure MatrixFieldDirections (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (leftOps : QuatActionOps W false) (S R_i : W →ₗ[ℝ] W) (r : ℕ)
    extends FieldDirections W leftOps r where
  scalar_equiv : ∀ m : Fin r, S (xi m) = leftOps.Iop (xi m)
  diag_equiv : ∀ m : Fin r, R_i (xi m) = leftOps.Iop (xi m)

/-- Extracted nonreal character directions (Conclusion of Proposition 3.1(ii)):
`r_χ` vectors `ξ_1, …, ξ_{r_χ}` in `W` satisfying `ξ_i k = γ(k) (ξ_i π(k))` and the exact
Gram law `⟨ξ_i a, ξ_j a'⟩ = δ_{ij} Re(χ(a (a')⁻¹))`. -/
structure CharDirections {H : Type*} [Group H] [Fintype H] (χ : H →* ℂˣ)
    (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (leftOps : QuatActionOps W false) (rightOps : QuatActionOps W true)
    (actH : H →* (W →ₗ[ℝ] W)) (rChi : ℕ) where
  xi : Fin rChi → W
  quat_equiv : ∀ (m : Fin rChi) (q : Quaternion ℝ),
    rightOps.apply q (xi m) = leftOps.apply q (xi m)
  gram_law : ∀ (i j : Fin rChi) (a a' : H),
    ⟪actH a (xi i), actH a' (xi j)⟫ =
      if i = j then (χ (a * a'⁻¹) : ℂ).re else 0

end BSDRankCM
