module

public import NewmanParity.LevelThreeTateQuotient
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-!
# Tate coordinates for an ordinary characteristic-two mark

Translate the given point to the origin, take its tangent as the new
horizontal axis, and scale by `a₁`. Because twice the point is its negative,
the tangent meets the cubic to third order at the mark.
-/

public section

open WeierstrassCurve

namespace NewmanParity

variable {F : Type*} [Field F] [CharP F 2] [DecidableEq F]

/-- Every affine generator of order three on an ordinary characteristic-two elliptic
curve has a smooth Tate form, obtained by a change of variables taking the generator
to the origin. The coordinate of the mark is preserved. -/
theorem exists_levelThreeTateNormalization (W : WeierstrassCurve F) [W.IsElliptic]
    (hj : W.j ≠ 0) {r y : F} (h : W.toAffine.Nonsingular r y)
    (hP : addOrderOf (Affine.Point.some r y h) = 3) :
    ∃ (b : F) (C : VariableChange F),
      C.r = r ∧ C.t = y ∧ C • W = levelThreeTateCurve b ∧
      b ≠ 0 ∧ b + 1 ≠ 0 ∧
      levelThreeMarkedCoordinate (levelThreeTateCurve b) 0 = levelThreeMarkedCoordinate W r := by
  let P : W.toAffine.Point := .some r y h
  have h₂P : P + P = -P := by
    rw [← add_eq_zero_iff_eq_neg, ← show (3 : ℕ) • P = (P + P) + P by abel]
    exact hP ▸ addOrderOf_nsmul_eq_zero P
  have hy : y ≠ W.toAffine.negY r y := by
    intro he
    exact Affine.Point.some_ne_zero h (neg_eq_zero.mp
      (h₂P.symm.trans (Affine.Point.add_self_of_Y_eq he)))
  have h₁ : W.a₁ ≠ 0 := fun he ↦ hj (W.j_eq_zero_of_char_two he)
  have h₂ : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have h₃ : (3 : F) = 1 := by linear_combination h₂
  let s := W.toAffine.slope r r y y
  have hden : y - W.toAffine.negY r y = W.a₁ * r + W.a₃ := by
    rw [Affine.negY]
    dsimp only [toAffine]
    linear_combination y * h₂
  have hlin : s * (W.a₁ * r + W.a₃) = r ^ 2 + W.a₄ - W.a₁ * y := by
    have hs : s = (r ^ 2 + W.a₄ - W.a₁ * y) / (W.a₁ * r + W.a₃) := by
      dsimp only [s]
      rw [Affine.slope_of_Y_ne rfl hy, hden, h₂, h₃, zero_mul, zero_mul, add_zero, one_mul]
    exact (eq_div_iff (hden ▸ sub_ne_zero.mpr hy)).mp hs
  have hx : W.toAffine.addX r r s = r := by
    have hx' := Affine.Point.add_self_of_Y_ne (h₁ := h) hy
    have he := congrArg (fun Q : W.toAffine.Point ↦ Q.xRep 0) (hx'.symm.trans h₂P)
    simpa only [P, Affine.Point.xRep_some, Affine.Point.xRep_neg, Matrix.cons_val_zero] using he
  let b := (W.a₁ * r + W.a₃) / W.a₁ ^ 3
  let C : VariableChange F := ⟨Units.mk0 W.a₁ h₁, r, s, y⟩
  have hC : C • W = levelThreeTateCurve b := by
    rw [levelThreeTateCurve_def]
    apply WeierstrassCurve.ext
    · simp only [variableChange_a₁, C, Units.val_inv_eq_inv_val,
        Units.val_mk0, h₂, zero_mul, add_zero, inv_mul_cancel₀ h₁]
    · rw [variableChange_a₂]
      change _ * (W.a₂ - s * W.a₁ + 3 * r - s ^ 2) = 0
      have he : W.a₂ - s * W.a₁ + 3 * r - s ^ 2 = 0 := by
        dsimp only [Affine.addX, toAffine] at hx
        linear_combination -hx
      rw [he, mul_zero]
    · simp only [variableChange_a₃, C, Units.val_inv_eq_inv_val,
        Units.val_mk0, h₂, zero_mul, add_zero, b, div_eq_mul_inv, inv_pow]
      ring
    · rw [variableChange_a₄]
      change _ * (W.a₄ - s * W.a₃ + 2 * r * W.a₂ -
        (y + r * s) * W.a₁ + 3 * r ^ 2 - 2 * s * y) = 0
      have he : W.a₄ - s * W.a₃ + 2 * r * W.a₂ -
          (y + r * s) * W.a₁ + 3 * r ^ 2 - 2 * s * y = 0 := by
        rw [h₃, h₂]
        linear_combination -hlin
      rw [he, mul_zero]
    · rw [variableChange_a₆]
      change _ * (W.a₆ + r * W.a₄ + r ^ 2 * W.a₂ + r ^ 3 -
        y * W.a₃ - y ^ 2 - r * y * W.a₁) = 0
      have he : W.a₆ + r * W.a₄ + r ^ 2 * W.a₂ + r ^ 3 -
          y * W.a₃ - y ^ 2 - r * y * W.a₁ = 0 := by
        have heq := (Affine.equation_iff r y).mp h.1
        dsimp only [toAffine] at heq
        linear_combination -heq
      rw [he, mul_zero]
  have hΔne : b ^ 3 * (b + 1) ≠ 0 := by
    rw [← levelThreeTateCurve_delta b, ← hC]
    exact isUnit_iff_ne_zero.mp (C • W).isUnit_Δ
  have hb : b ≠ 0 := fun he ↦ hΔne (by simp [he])
  have hb₁ : b + 1 ≠ 0 := (mul_ne_zero_iff.mp hΔne).2
  refine ⟨b, C, rfl, rfl, hC, hb, hb₁, ?_⟩
  simpa only [hC, mul_zero, zero_add, C] using levelThreeMarkedCoordinate_variableChange W C 0

end NewmanParity
