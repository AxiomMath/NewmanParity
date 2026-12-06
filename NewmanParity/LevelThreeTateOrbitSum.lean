import NewmanParity.LevelThreeMarkedReduction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The actual order-three orbit sums in integral Tate coordinates

In any characteristic the two translations by the marked generator give
explicit coordinate sums, and the sums satisfy the integral Vélu equation.
-/

open WeierstrassCurve

namespace NewmanParity

variable {F : Type*} [Field F]

/-- Both affine coordinates on a point, set to zero at the point at infinity. -/
def levelThreeAffineCoords {W : WeierstrassCurve F} : W.toAffine.Point → F × F
  | .zero => (0, 0)
  | .some x y _ => (x, y)

/-- The integral version of the second coordinate of the normalized quotient.
This reduces to `levelThreeTateQuotientY` in characteristic two. -/
def levelThreeIntegralTateQuotientY (b x y : F) : F :=
  (1 - b / x ^ 2 - 2 * b ^ 2 / x ^ 3) * y - b / x - 2 * b ^ 2 / x ^ 2 - b ^ 3 / x ^ 3

/-- The two explicit quotient functions satisfy the integral target equation. -/
theorem levelThreeIntegralTateTarget_equation (b x y : F) (hx : x ≠ 0)
    (h : (levelThreeIntegralTateSource b).toAffine.Equation x y) :
    (levelThreeIntegralTateTarget b).toAffine.Equation
      (levelThreeTateQuotientX b x) (levelThreeIntegralTateQuotientY b x y) := by
  rw [Affine.equation_iff] at h ⊢
  simp only [levelThreeIntegralTateSource, levelThreeIntegralTateTarget, toAffine, one_mul,
    zero_mul, add_zero] at h ⊢
  unfold levelThreeIntegralTateQuotientY
  rw [levelThreeTateQuotientX_def]
  field_simp
  linear_combination (x ^ 3 - b * x - 2 * b ^ 2) ^ 2 * h

variable [DecidableEq F]

private theorem integralTate_coords_translate {b x y c : F} (hx : x ≠ 0)
    (h : (levelThreeIntegralTateSource b).toAffine.Nonsingular x y)
    (hc : (levelThreeIntegralTateSource b).toAffine.Nonsingular 0 c) :
    let l := (y - c) / x
    let u := l ^ 2 + l - x
    levelThreeAffineCoords (Affine.Point.some x y h + Affine.Point.some 0 c hc) =
      (u, - (l + 1) * u - c - b) := by
  rw [Affine.Point.add_of_X_ne hx]
  dsimp only [levelThreeAffineCoords]
  apply Prod.ext
  · simp [Affine.addX, Affine.slope_of_X_ne hx, levelThreeIntegralTateSource, toAffine]
  · simp only [Affine.addY, Affine.negY, Affine.negAddY, Affine.addX,
      Affine.slope_of_X_ne hx, sub_zero, levelThreeIntegralTateSource, toAffine]
    field_simp
    ring

private theorem integralTate_coords_translate_mark {b x y : F} (hx : x ≠ 0)
    (h : (levelThreeIntegralTateSource b).toAffine.Nonsingular x y)
    (h₀ : (levelThreeIntegralTateSource b).toAffine.Nonsingular 0 0) :
    let W := levelThreeIntegralTateSource b
    let P : W.toAffine.Point := .some 0 0 h₀
    levelThreeAffineCoords (Affine.Point.some x y h + P) =
        (-b * y / x ^ 2, -(y / x + 1) * (-b * y / x ^ 2) - b) ∧
    levelThreeAffineCoords (Affine.Point.some x y h - P) =
        (b * (y + x + b) / x ^ 2, -((y + b) / x + 1) * (b * (y + x + b) / x ^ 2)) := by
  have he := (Affine.equation_iff x y).mp h.1
  simp only [levelThreeIntegralTateSource, toAffine, one_mul, zero_mul, add_zero] at he
  have hu : (y / x) ^ 2 + y / x - x = -b * y / x ^ 2 := by
    field_simp
    linear_combination he
  have hv : ((y + b) / x) ^ 2 + (y + b) / x - x = b * (y + x + b) / x ^ 2 := by
    field_simp
    linear_combination he
  constructor
  · simpa only [sub_zero, hu] using integralTate_coords_translate hx h h₀
  · rw [sub_eq_add_neg, Affine.Point.neg_some]
    have hn : (levelThreeIntegralTateSource b).toAffine.negY 0 0 = -b := by
      simp [Affine.negY, toAffine, levelThreeIntegralTateSource]
    simp only [hn]
    rw [integralTate_coords_translate hx h]
    simp only [sub_neg_eq_add, hv, add_sub_cancel_right]

/-- On every affine point with nonzero abscissa, the actual orbit sums for the
mark `(0,0)` give the literal integral quotient coordinates. -/
theorem levelThreeIntegralTateOrbitSum_eq {b x y : F} (hx : x ≠ 0)
    (h : (levelThreeIntegralTateSource b).toAffine.Nonsingular x y)
    (h₀ : (levelThreeIntegralTateSource b).toAffine.Nonsingular 0 0) :
    let W := levelThreeIntegralTateSource b
    let P : W.toAffine.Point := .some 0 0 h₀
    let Q : W.toAffine.Point := .some x y h
    levelThreeAffineCoords Q + levelThreeAffineCoords (Q + P) + levelThreeAffineCoords (Q - P) -
        (levelThreeAffineCoords P + levelThreeAffineCoords (-P)) =
      (levelThreeTateQuotientX b x, levelThreeIntegralTateQuotientY b x y) := by
  dsimp only
  obtain ⟨hu, hv⟩ := integralTate_coords_translate_mark hx h h₀
  rw [hu, hv, Affine.Point.neg_some]
  have hn : (levelThreeIntegralTateSource b).toAffine.negY 0 0 = -b := by
    simp [Affine.negY, toAffine, levelThreeIntegralTateSource]
  simp only [levelThreeAffineCoords, hn, levelThreeTateQuotientX_def,
    levelThreeIntegralTateQuotientY]
  apply Prod.ext <;> dsimp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] <;>
    field_simp <;> ring

/-- The actual orbit sums on the integral Tate source satisfy the normalized
Vélu equation over the same field. -/
theorem levelThreeIntegralTateOrbitSum_equation {b x y : F} (hx : x ≠ 0)
    (h : (levelThreeIntegralTateSource b).toAffine.Nonsingular x y)
    (h₀ : (levelThreeIntegralTateSource b).toAffine.Nonsingular 0 0) :
    let W := levelThreeIntegralTateSource b
    let P : W.toAffine.Point := .some 0 0 h₀
    let Q : W.toAffine.Point := .some x y h
    let q := levelThreeAffineCoords Q + levelThreeAffineCoords (Q + P) +
      levelThreeAffineCoords (Q - P) - (levelThreeAffineCoords P + levelThreeAffineCoords (-P))
    (levelThreeIntegralTateTarget b).toAffine.Equation q.1 q.2 := by
  dsimp only
  rw [levelThreeIntegralTateOrbitSum_eq hx h h₀]
  exact levelThreeIntegralTateTarget_equation b x y hx h.1

end NewmanParity
