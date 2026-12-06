module

public import NewmanParity.LevelSixEllipticMatrices
import all NewmanParity.LevelSixEllipticMatrices
import all NewmanParity.LevelSixOrientations
import all NewmanParity.LevelSixOrientedTraces
import all NewmanParity.PositiveCMForms
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Conjugacy of the determinant representatives

Inverse substitution on the elliptic fixed-point quadratic corresponds to
conjugation of the integral matrix, without normalizing its determinant or
removing content from its quadratic form.
-/

public section

open Matrix UpperHalfPlane
open scoped MatrixGroups

namespace NewmanParity

private def levelSixOrientedGammaTransform {d : ℕ} {β : ZMod 12}
    (hd : 0 < d) (Q : LevelSixOrientedCMForm d β) (g : CongruenceSubgroup.Gamma0 6) :
    LevelSixOrientedCMForm d β :=
  ⟨Q.val.gammaTransform hd g, (Q.val.orientation_gammaTransform hd g).trans Q.property⟩

/-- Conjugation by the integral level-six group acts on the fixed-point forms
by inverse integral substitution. -/
def LevelSixEllipticMatrix.conjGamma {n d : ℕ} {r : ℤ} {β : ZMod 12}
    (hd : 0 < d) (hD : (d : ℤ) = 4 * n - r ^ 2) (M : LevelSixEllipticMatrix n r β)
    (g : CongruenceSubgroup.Gamma0 6) : LevelSixEllipticMatrix n r β :=
  .ofOrientedForm hD (levelSixOrientedGammaTransform hd (M.toOrientedForm hD) g)

private theorem LevelSixEllipticMatrix.toOrientedForm_conjGamma {n d : ℕ} {r : ℤ} {β : ZMod 12}
    (hd : 0 < d) (hD : (d : ℤ) = 4 * n - r ^ 2) (M : LevelSixEllipticMatrix n r β)
    (g : CongruenceSubgroup.Gamma0 6) :
    (M.conjGamma hd hD g).toOrientedForm hD =
      levelSixOrientedGammaTransform hd (M.toOrientedForm hD) g :=
  (levelSixEllipticMatrixEquiv hD).apply_symm_apply _

/-- The underlying matrix operation is literally `g M g⁻¹`. -/
theorem levelSixEllipticMatrix_conjGamma_matrix {n d : ℕ} {r : ℤ} {β : ZMod 12}
    (hd : 0 < d) (hD : (d : ℤ) = 4 * n - r ^ 2) (M : LevelSixEllipticMatrix n r β)
    (g : CongruenceSubgroup.Gamma0 6) :
    (M.conjGamma hd hD g).matrix =
      ((g : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * M.matrix *
        (((g : SL(2, ℤ))⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) := by
  let G : SL(2, ℤ) := g
  let x := G 0 0
  let y := G 0 1
  let z := G 1 0
  let w := G 1 1
  let u := M.matrix 0 0
  let v := M.matrix 0 1
  let s := M.matrix 1 0
  let t := M.matrix 1 1
  let Q' := levelSixOrientedGammaTransform hd (M.toOrientedForm hD) g
  have hx : x * w - y * z = 1 := by
    simpa only [Matrix.det_fin_two] using G.det_coe
  have ht : u + t = r := M.trace
  have ha : Q'.val.a = s * w ^ 2 + (t - u) * w * (-z) + (-v) * z ^ 2 := by
    unfold Q' levelSixOrientedGammaTransform LevelSixCMForm.gammaTransform
    exact PositiveCMForm.slTransform_a hd _ G
  have hb : Q'.val.b = -(2 * s * w * y) + (t - u) * (x * w + y * z) - 2 * (-v) * z * x := rfl
  have hc : Q'.val.c = s * y ^ 2 + (t - u) * (-y) * x + (-v) * x ^ 2 := rfl
  obtain ⟨h₀, h₁⟩ := matrix_of_orientedForm_entries hD Q'
  change !![(r - Q'.val.b) / 2, -Q'.val.c; Q'.val.a, (r + Q'.val.b) / 2] =
    (G : Matrix (Fin 2) (Fin 2) ℤ) * M.matrix * (↑(G⁻¹) : Matrix (Fin 2) (Fin 2) ℤ)
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
  · change (r - Q'.val.b) / 2 = (x * u + y * s) * w + (x * v + y * t) * (-z)
    apply mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0)
    rw [h₀, hb]
    linear_combination -ht - (u + t) * hx
  · change -Q'.val.c = (x * u + y * s) * (-y) + (x * v + y * t) * x
    rw [hc]
    ring
  · change Q'.val.a = (z * u + w * s) * w + (z * v + w * t) * (-z)
    rw [ha]
    ring
  · change (r + Q'.val.b) / 2 = (z * u + w * s) * (-y) + (z * v + w * t) * x
    apply mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0)
    rw [h₁, hb]
    linear_combination -ht - (u + t) * hx

/-- The ordinary oriented CM orbit relation is exactly integral conjugacy
of the corresponding positive-lower-left matrices. -/
theorem levelSixEllipticMatrix_conjugate_iff {n d : ℕ} {r : ℤ} {β : ZMod 12}
    (hd : 0 < d) (hD : (d : ℤ) = 4 * n - r ^ 2) (M N : LevelSixEllipticMatrix n r β) :
    levelSixOrientedCMOrbitRel hd β (M.toOrientedForm hD) (N.toOrientedForm hD) ↔
      ∃ g : CongruenceSubgroup.Gamma0 6, N.matrix =
        ((g : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * M.matrix *
          (((g : SL(2, ℤ))⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) := by
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨γ, hγ⟩ := (mem_levelSixOrdinaryProjectiveGroup_iff g.val).mp g.property
    have hpoints : (γ : SL(2, ℤ)) • (N.toOrientedForm hD).val.point hd =
        (M.toOrientedForm hD).val.point hd := by
      change g.val ((N.toOrientedForm hD).val.point hd) = _ at hg
      simpa only [← hγ, levelSixGammaPerm_apply] using hg
    have hpoints' : (γ⁻¹ : CongruenceSubgroup.Gamma0 6).val • (M.toOrientedForm hD).val.point hd =
        (N.toOrientedForm hD).val.point hd := by
      change ((γ : SL(2, ℤ))⁻¹) • (M.toOrientedForm hD).val.point hd = _
      rw [← hpoints, inv_smul_smul]
    refine ⟨γ⁻¹, ?_⟩
    rw [← levelSixEllipticMatrix_conjGamma_matrix hd hD M γ⁻¹]
    congr 1
    apply (levelSixEllipticMatrixEquiv hD).injective
    change N.toOrientedForm hD = (M.conjGamma hd hD γ⁻¹).toOrientedForm hD
    rw [LevelSixEllipticMatrix.toOrientedForm_conjGamma]
    apply Subtype.ext
    apply LevelSixCMForm.point_injective hd
    change (N.toOrientedForm hD).val.point hd =
      ((M.toOrientedForm hD).val.gammaTransform hd γ⁻¹).point hd
    rw [LevelSixCMForm.point_gammaTransform, hpoints']
  · rintro ⟨γ, hγ⟩
    have he : N = M.conjGamma hd hD γ :=
      LevelSixEllipticMatrix.ext (hγ.trans (levelSixEllipticMatrix_conjGamma_matrix hd hD M γ).symm)
    rw [he, LevelSixEllipticMatrix.toOrientedForm_conjGamma]
    have hγinv : levelSixGammaPerm γ⁻¹ ∈ levelSixOrdinaryProjectiveGroup :=
      (mem_levelSixOrdinaryProjectiveGroup_iff _).mpr ⟨γ⁻¹, rfl⟩
    refine ⟨⟨levelSixGammaPerm γ⁻¹, hγinv⟩, ?_⟩
    change levelSixGammaPerm γ⁻¹ (((M.toOrientedForm hD).val.gammaTransform hd γ).point hd) =
      (M.toOrientedForm hD).val.point hd
    rw [levelSixGammaPerm_apply, LevelSixCMForm.point_gammaTransform]
    exact inv_smul_smul _ _

/-- Conjugacy classes with the fixed determinant, trace and orientation. -/
noncomputable def levelSixEllipticMatrixConjRel {n d : ℕ} {r : ℤ} (β : ZMod 12)
    (hd : 0 < d) (hD : (d : ℤ) = 4 * n - r ^ 2) : Setoid (LevelSixEllipticMatrix n r β) :=
  Setoid.comap (LevelSixEllipticMatrix.toOrientedForm hD) (levelSixOrientedCMOrbitRel hd β)

/-- The matrix conjugacy classes are exactly the oriented CM orbits. -/
noncomputable def levelSixEllipticMatrixConjEquiv {n d : ℕ} {r : ℤ} (β : ZMod 12)
    (hd : 0 < d) (hD : (d : ℤ) = 4 * n - r ^ 2) :
    Quotient (levelSixEllipticMatrixConjRel β hd hD) ≃ LevelSixOrientedCMOrbit hd β where
  toFun := Quotient.map (LevelSixEllipticMatrix.toOrientedForm hD) fun _ _ h ↦ h
  invFun := Quotient.map (LevelSixEllipticMatrix.ofOrientedForm hD) fun Q R h ↦ by
    change levelSixOrientedCMOrbitRel hd β
      ((levelSixEllipticMatrixEquiv hD) ((levelSixEllipticMatrixEquiv hD).symm Q))
      ((levelSixEllipticMatrixEquiv hD) ((levelSixEllipticMatrixEquiv hD).symm R))
    simpa only [Equiv.apply_symm_apply] using h
  left_inv := by
    intro x
    refine Quotient.inductionOn x fun M ↦ ?_
    let e := levelSixEllipticMatrixEquiv (β := β) hD
    change Quotient.mk _ (e.symm (e M)) = Quotient.mk _ M
    rw [Equiv.symm_apply_apply]
  right_inv := by
    intro x
    refine Quotient.inductionOn x fun Q ↦ ?_
    let e := levelSixEllipticMatrixEquiv (β := β) hD
    change Quotient.mk _ (e (e.symm Q)) = Quotient.mk _ Q
    rw [Equiv.apply_symm_apply]

end NewmanParity
