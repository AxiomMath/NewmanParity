import NewmanParity.CMSelfIsogeny

/-!
# Small square norms in the maximal CM order

A non-scalar element of norm four or nine would yield
`x² + D y² = 4 n²` with `y ≠ 0`. In the split progression only `D = 23`
could meet the size bound; the remaining integer square is impossible.
-/

open NumberField QuadraticAlgebra

namespace NewmanParity

/-- The determinant norm in the maximal order is the quadratic-basis norm. -/
theorem algebraNorm_cmOrderEquivRingOfIntegers (D : ℕ) (hD : D % 24 = 23) (hsq : Squarefree D)
    (x : CMOrder D) : Algebra.norm ℤ (cmOrderEquivRingOfIntegers D hD hsq x) = x.norm := by
  let e := (cmOrderEquivRingOfIntegers D hD hsq).toIntAlgEquiv
  change Algebra.norm ℤ (e x) = _
  rw [Algebra.norm_eq_of_algEquiv e, Algebra.norm_eq_matrix_det
    (QuadraticAlgebra.basis (-(cmShift D : ℤ)) 1), Matrix.det_fin_two,
    Algebra.leftMulMatrix_apply]
  simp only [LinearMap.toMatrix_apply, QuadraticAlgebra.basis_apply_zero,
    QuadraticAlgebra.basis_apply_one]
  change (x * 1).re * (x * ω).im - (x * ω).re * (x * 1).im = x.norm
  simp [QuadraticAlgebra.norm_def]
  ring

/-- No integer solution of the small-square norm equation has a nonzero
quadratic coefficient in the split discriminant progression. -/
theorem cm_small_square_norm_equation {D n : ℕ} (hD : D % 24 = 23) (hn : n = 2 ∨ n = 3)
    {x y : ℤ} (h : x ^ 2 + (D : ℤ) * y ^ 2 = 4 * (n : ℤ) ^ 2) : y = 0 := by
  by_contra hy
  have hy1 : 1 ≤ y ^ 2 := by
    rcases lt_or_gt_of_ne hy with hy | hy
    · have h' : y ≤ -1 := by omega
      nlinarith [mul_nonneg (show 0 ≤ -1 - y by omega) (show 0 ≤ -1 - y by omega)]
    · have h' : 1 ≤ y := by omega
      nlinarith [mul_nonneg (show 0 ≤ y - 1 by omega) (show 0 ≤ y - 1 by omega)]
  have hDy : (D : ℤ) ≤ (D : ℤ) * y ^ 2 := by
    simpa using mul_le_mul_of_nonneg_left hy1 (Int.natCast_nonneg D)
  have hn36 : 4 * (n : ℤ) ^ 2 ≤ 36 := by rcases hn with rfl | rfl <;> decide
  have hD36 : D ≤ 36 := by exact_mod_cast (show (D : ℤ) ≤ 36 by nlinarith [sq_nonneg x])
  have hD23 : D = 23 := by omega
  subst D
  rcases hn with rfl | rfl
  · norm_num at h
    linarith [sq_nonneg x]
  · norm_num at h
    have hylt : y ^ 2 < 2 := by linarith [sq_nonneg x]
    have hxy : x ^ 2 = 13 := by
      have hye : y ^ 2 = 1 := by omega
      linarith
    have hxl : -4 < x := by
      by_contra! hh
      nlinarith [mul_nonneg (show 0 ≤ -x - 4 by omega) (show 0 ≤ -x - 4 by omega)]
    have hxu : x < 4 := by
      by_contra! hh
      nlinarith [mul_nonneg (show 0 ≤ x - 4 by omega) (show 0 ≤ x - 4 by omega)]
    interval_cases x <;> norm_num at hxy

/-- An element of norm four or nine in the maximal order is a rational
integer, of absolute value respectively two or three. -/
theorem cm_eq_intCast_or_neg_of_algebraNorm_eq_small_square {D n : ℕ} (hD : D % 24 = 23)
    (hsq : Squarefree D) (hn : n = 2 ∨ n = 3) (a : 𝓞 (CMField D))
    (ha : Algebra.norm ℤ a = (n : ℤ) ^ 2) : a = (n : 𝓞 (CMField D)) ∨ a = -(n : 𝓞 (CMField D)) := by
  obtain ⟨x, rfl⟩ := (cmOrderEquivRingOfIntegers D hD hsq).surjective a
  rw [algebraNorm_cmOrderEquivRingOfIntegers] at ha
  have hshift : 4 * (cmShift D : ℤ) = (D : ℤ) + 1 := by
    unfold cmShift
    omega
  rw [QuadraticAlgebra.norm_def] at ha
  have he : (2 * x.re + x.im) ^ 2 + (D : ℤ) * x.im ^ 2 = 4 * (n : ℤ) ^ 2 := by
    linear_combination 4 * ha - x.im ^ 2 * hshift
  have hi := cm_small_square_norm_equation hD hn he
  simp only [hi, mul_zero, add_zero, sub_zero] at ha
  have hr : (x.re - (n : ℤ)) * (x.re + (n : ℤ)) = 0 := by linear_combination ha
  rcases mul_eq_zero.mp hr with hr | hr
  · left
    rw [← map_natCast (cmOrderEquivRingOfIntegers D hD hsq)]
    congr 1
    exact QuadraticAlgebra.ext (by simpa using sub_eq_zero.mp hr) (by simpa using hi)
  · right
    rw [← map_natCast (cmOrderEquivRingOfIntegers D hD hsq), ← map_neg]
    congr 1
    exact QuadraticAlgebra.ext (by simpa using eq_neg_of_add_eq_zero_left hr) (by simpa using hi)

end NewmanParity
