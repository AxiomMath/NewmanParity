module

public import NewmanParity.LevelSixDeterminantTwists
import all NewmanParity.LevelSixHauptmodulRamification
import all NewmanParity.LevelSixEllipticMatrices
import all NewmanParity.LevelSixDeterminantCosets
import all NewmanParity.LevelSixCMOrbits
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Fixed-point quadratics of the determinant twists

A raw matrix fixing a point in the upper half-plane is either a scalar
matrix or determines an elliptic quadratic. The positive lower-left
normalization retains all quadratic content. In the degree-`e` branch,
the raw discriminant is `r² - 4en` and the two congruences are
`2e | r - b` and `2e | r + b`.
-/

public section

open Matrix UpperHalfPlane
open scoped MatrixGroups

namespace NewmanParity

variable {n : ℕ}

private theorem LevelSixDeterminantMatrix.coe_realMatrix_smul (A : LevelSixDeterminantMatrix n)
    (hn : 0 < n) (z : ℍ) : (A.realMatrix hn • z : ℍ) =
      ((A.matrix 0 0 : ℂ) * (z : ℂ) + (A.matrix 0 1 : ℂ)) /
        ((A.matrix 1 0 : ℂ) * (z : ℂ) + (A.matrix 1 1 : ℂ)) := by
  have hd : 0 < (A.realMatrix hn).det.val := by
    rw [A.realMatrix_det]
    exact_mod_cast hn
  rw [coe_smul_of_det_pos hd, UpperHalfPlane.num, UpperHalfPlane.denom]
  change (((A.matrix 0 0 : ℝ) : ℂ) * (z : ℂ) + ((A.matrix 0 1 : ℝ) : ℂ)) /
      ((((A.matrix 1 0 : ℝ)) : ℂ) * (z : ℂ) + ((A.matrix 1 1 : ℝ) : ℂ)) = _
  push_cast
  rfl

private theorem LevelSixDeterminantMatrix.denom_ne_zero (A : LevelSixDeterminantMatrix n)
    (hn : 0 < n) (z : ℍ) :
    (A.matrix 1 0 : ℂ) * (z : ℂ) + (A.matrix 1 1 : ℂ) ≠ 0 := by
  have h := UpperHalfPlane.denom_ne_zero (A.realMatrix hn) z
  rw [UpperHalfPlane.denom] at h
  change (((A.matrix 1 0 : ℝ) : ℂ) * (z : ℂ) + ((A.matrix 1 1 : ℝ) : ℂ)) ≠ 0 at h
  push_cast at h
  exact h

private theorem LevelSixDeterminantMatrix.fixed_equations (A : LevelSixDeterminantMatrix n)
    (hn : 0 < n) (z : ℍ) (hz : A.realMatrix hn • z = z) :
    2 * (A.matrix 1 0 : ℝ) * z.re + (A.matrix 1 1 : ℝ) - (A.matrix 0 0 : ℝ) = 0 ∧
    (A.matrix 1 0 : ℝ) * (z.re ^ 2 - z.im ^ 2) +
      ((A.matrix 1 1 : ℝ) - (A.matrix 0 0 : ℝ)) * z.re - (A.matrix 0 1 : ℝ) = 0 := by
  have hfix := congrArg (fun w : ℍ ↦ (w : ℂ)) hz
  rw [A.coe_realMatrix_smul] at hfix
  have h := (div_eq_iff (A.denom_ne_zero hn z)).mp hfix
  have hq : (A.matrix 1 0 : ℂ) * (z : ℂ) ^ 2 +
      ((A.matrix 1 1 : ℂ) - (A.matrix 0 0 : ℂ)) * (z : ℂ) - (A.matrix 0 1 : ℂ) = 0 := by
    linear_combination -h
  have hi : (2 * (A.matrix 1 0 : ℝ) * z.re + (A.matrix 1 1 : ℝ) -
      (A.matrix 0 0 : ℝ)) * z.im = 0 := by
    have hIm := congrArg Complex.im hq
    simp [pow_two, Complex.mul_im, Complex.mul_re, Complex.add_im, Complex.sub_im] at hIm
    linear_combination hIm
  refine ⟨(mul_eq_zero.mp hi).resolve_right z.im_pos.ne', ?_⟩
  have hRe := congrArg Complex.re hq
  simp [pow_two, Complex.mul_im, Complex.mul_re, Complex.add_re, Complex.sub_re] at hRe
  linear_combination hRe

/-- If the lower-left entry of a matrix fixing a point of `ℍ` is zero,
then the matrix is scalar. The determinant is therefore a square even
if this matrix came from a nonidentity twist. -/
theorem LevelSixDeterminantMatrix.eq_smul_one_of_fixed_of_lowerLeft_eq_zero
    (A : LevelSixDeterminantMatrix n) (hn : 0 < n) (z : ℍ) (hz : A.realMatrix hn • z = z)
    (hc : A.matrix 1 0 = 0) : A.matrix = A.matrix 0 0 • 1 := by
  obtain ⟨hi, hr⟩ := A.fixed_equations hn z hz
  have hda : A.matrix 1 1 = A.matrix 0 0 := by
    have : (A.matrix 1 1 : ℝ) = (A.matrix 0 0 : ℝ) := by simpa [hc, sub_eq_zero] using hi
    exact_mod_cast this
  have hb : A.matrix 0 1 = 0 := by
    have : (A.matrix 0 1 : ℝ) = 0 := by simpa [hc, hda] using hr
    exact_mod_cast this
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.smul_apply, hc, hda, hb]

private theorem LevelSixDeterminantMatrix.realMatrix_smul_eq_self_of_eq_smul_one
    (A : LevelSixDeterminantMatrix n) (hn : 0 < n) (k : ℤ) (h : A.matrix = k • 1)
    (z : ℍ) : A.realMatrix hn • z = z := by
  apply UpperHalfPlane.ext
  rw [A.coe_realMatrix_smul]
  have h₀ : A.matrix 0 0 = k := by simp [h, Matrix.smul_apply]
  have h₁ : A.matrix 1 1 = k := by simp [h, Matrix.smul_apply]
  have hb : A.matrix 0 1 = 0 := by simp [h, Matrix.smul_apply]
  have hc : A.matrix 1 0 = 0 := by simp [h, Matrix.smul_apply]
  apply (div_eq_iff (A.denom_ne_zero hn z)).mpr
  simp [h₀, h₁, hb, hc, mul_comm]

/-- At an actual fixed point the positive discriminant parameter is
`4n - r² = 4c²·(Im z)²` over the reals. -/
theorem LevelSixDeterminantMatrix.four_det_sub_trace_sq_of_fixed
    (A : LevelSixDeterminantMatrix n) (hn : 0 < n) (z : ℍ) (hz : A.realMatrix hn • z = z) :
    4 * (n : ℝ) - ((A.matrix 0 0 : ℝ) + (A.matrix 1 1 : ℝ)) ^ 2 =
      4 * (A.matrix 1 0 : ℝ) ^ 2 * z.im ^ 2 := by
  obtain ⟨hi, hr⟩ := A.fixed_equations hn z hz
  have hd := A.determinant
  rw [Matrix.det_fin_two] at hd
  have hdet : (A.matrix 0 0 : ℝ) * (A.matrix 1 1 : ℝ) -
      (A.matrix 0 1 : ℝ) * (A.matrix 1 0 : ℝ) = (n : ℝ) := by exact_mod_cast hd
  linear_combination 4 * (A.matrix 1 0 : ℝ) * hr - 4 * hdet -
    (2 * (A.matrix 1 0 : ℝ) * z.re + (A.matrix 1 1 : ℝ) - (A.matrix 0 0 : ℝ)) * hi

private def LevelSixDeterminantMatrix.neg (A : LevelSixDeterminantMatrix n) :
    LevelSixDeterminantMatrix n := by
  refine ⟨-A.matrix, ?_, ?_⟩
  · rw [Matrix.det_fin_two]
    simp only [Matrix.neg_apply, neg_mul_neg, ← Matrix.det_fin_two, A.determinant]
  · exact dvd_neg.mpr A.level

private theorem LevelSixDeterminantMatrix.realMatrix_neg_smul (A : LevelSixDeterminantMatrix n)
    (hn : 0 < n) (z : ℍ) : A.neg.realMatrix hn • z = A.realMatrix hn • z := by
  apply UpperHalfPlane.ext
  rw [A.neg.coe_realMatrix_smul, A.coe_realMatrix_smul]
  simp only [LevelSixDeterminantMatrix.neg, Matrix.neg_apply, Int.cast_neg, neg_mul,
    ← neg_add, neg_div_neg_eq]

private theorem LevelSixDeterminantMatrix.exists_normalized_elliptic_of_fixed
    (A : LevelSixDeterminantMatrix n) (hn : 0 < n) (z : ℍ) (hz : A.realMatrix hn • z = z)
    (hc : A.matrix 1 0 ≠ 0) :
    ∃ (d : ℕ) (r : ℤ) (β : ZMod 12) (E : LevelSixEllipticMatrix n r β),
      ∃ (hd : 0 < d) (hD : (d : ℤ) = 4 * n - r ^ 2),
        z = (E.toOrientedForm hD).val.point hd ∧
        (E.matrix = A.matrix ∨ E.matrix = -A.matrix) ∧
        ∀ τ : ℍ, E.realMatrix hn • τ = A.realMatrix hn • τ := by
  have aux (B : LevelSixDeterminantMatrix n) (hB : 0 < B.matrix 1 0)
      (hfix : B.realMatrix hn • z = z) :
      ∃ (d : ℕ) (r : ℤ) (β : ZMod 12) (E : LevelSixEllipticMatrix n r β),
        ∃ (hd : 0 < d) (hD : (d : ℤ) = 4 * n - r ^ 2),
          z = (E.toOrientedForm hD).val.point hd ∧ E.matrix = B.matrix ∧
          ∀ τ : ℍ, E.realMatrix hn • τ = B.realMatrix hn • τ := by
    let r := B.matrix 0 0 + B.matrix 1 1
    let β : ZMod 12 := (B.matrix 1 1 - B.matrix 0 0 : ℤ)
    let E : LevelSixEllipticMatrix n r β := ⟨B.matrix, B.determinant, rfl, hB, B.level, rfl⟩
    have h₁ : (0 : ℝ) < 4 * (n : ℝ) - ((B.matrix 0 0 : ℝ) + (B.matrix 1 1 : ℝ)) ^ 2 := by
      rw [B.four_det_sub_trace_sq_of_fixed hn z hfix]
      have hBr : 0 < (B.matrix 1 0 : ℝ) := by exact_mod_cast hB
      positivity
    have h₂ : (0 : ℤ) < 4 * (n : ℤ) - r ^ 2 := by
      dsimp only [r]
      exact_mod_cast h₁
    let d := (4 * (n : ℤ) - r ^ 2).toNat
    have hD : (d : ℤ) = 4 * n - r ^ 2 := Int.toNat_of_nonneg h₂.le
    have hdZ : (0 : ℤ) < (d : ℤ) := by rwa [hD]
    have hd : (0 : ℕ) < d := by exact_mod_cast hdZ
    have he : E.toDeterminantMatrix = B := LevelSixDeterminantMatrix.ext rfl
    have hreal : E.realMatrix hn = B.realMatrix hn := by
      rw [← E.toDeterminantMatrix_realMatrix, he]
    refine ⟨d, r, β, E, hd, hD, ?_, rfl, fun τ ↦ congrArg (· • τ) hreal⟩
    exact (E.realMatrix_smul_eq_self_iff hd hD hn z).mp (hreal ▸ hfix)
  rcases lt_or_gt_of_ne hc with hc₁ | hc₁
  · have hneg : 0 < A.neg.matrix 1 0 := neg_pos.mpr hc₁
    obtain ⟨d, r, β, E, hd, hD, hz', he, hact⟩ :=
      aux A.neg hneg ((A.realMatrix_neg_smul hn z).trans hz)
    exact ⟨d, r, β, E, hd, hD, hz', Or.inr he,
      fun τ ↦ (hact τ).trans (A.realMatrix_neg_smul hn τ)⟩
  · obtain ⟨d, r, β, E, hd, hD, hz', he, hact⟩ := aux A hc₁ hz
    exact ⟨d, r, β, E, hd, hD, hz', Or.inl he, hact⟩

/-- In the raw degree-`e` branch, the exact diagonal divisibility conditions
are `2e | r - b` and `2e | r + b` on trace and middle coefficient. -/
theorem LevelSixEllipticMatrix.twist_diag_dvd_iff {d : ℕ} {r : ℤ} {β : ZMod 12}
    (E : LevelSixEllipticMatrix n r β) (hD : (d : ℤ) = 4 * n - r ^ 2) (e : ℤ) :
    (∀ i : Fin 2, e ∣ E.matrix i i) ↔
      2 * e ∣ r - (E.toOrientedForm hD).val.b ∧
      2 * e ∣ r + (E.toOrientedForm hD).val.b := by
  have h₀ : r - (E.toOrientedForm hD).val.b = 2 * E.matrix 0 0 := by
    change r - (E.matrix 1 1 - E.matrix 0 0) = _
    have := E.trace
    omega
  have h₁ : r + (E.toOrientedForm hD).val.b = 2 * E.matrix 1 1 := by
    change r + (E.matrix 1 1 - E.matrix 0 0) = _
    have := E.trace
    omega
  rw [h₀, h₁]
  constructor
  · intro h
    exact ⟨mul_dvd_mul_left 2 (h 0), mul_dvd_mul_left 2 (h 1)⟩
  · rintro ⟨h₀, h₁⟩ i
    fin_cases i
    · obtain ⟨k, hk⟩ := h₀
      exact ⟨k, mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) (by simpa [mul_assoc] using hk)⟩
    · obtain ⟨k, hk⟩ := h₁
      exact ⟨k, mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) (by simpa [mul_assoc] using hk)⟩

/-- Every zero of a moving factor is a root of its raw fixed form, including
when that form is imprimitive. Its factor is globally equal to the one
for the associated normalized elliptic matrix of the twisted determinant. -/
theorem levelSixMovingDeterminantCoset_exists_elliptic_of_zero (hn : 0 < n)
    (C : LevelSixMovingDeterminantCoset hn) (z : ℍ)
    (hz : levelSixDeterminantDiagonalFactor hn C.val z = 0) :
    ∃ (b c : Bool) (d : ℕ) (r : ℤ) (β : ZMod 12)
      (E : LevelSixEllipticMatrix (levelSixAtkinDegree b c * n) r β),
      ∃ (hd : 0 < d) (hD : (d : ℤ) = 4 * (levelSixAtkinDegree b c * n : ℕ) - r ^ 2),
        z = (E.toOrientedForm hD).val.point hd ∧
        (2 * (levelSixAtkinDegree b c : ℤ) ∣ r - (E.toOrientedForm hD).val.b) ∧
        (2 * (levelSixAtkinDegree b c : ℤ) ∣ r + (E.toOrientedForm hD).val.b) ∧
        ∀ τ : ℍ, levelSixDeterminantDiagonalFactor hn C.val τ = levelSixAnalyticJ τ -
          levelSixAnalyticJ (E.realMatrix (Nat.mul_pos (levelSixAtkinDegree_pos b c) hn) • τ) := by
  let M := Quotient.out C.val
  have hz' : levelSixDeterminantDiagonalFactor hn (Quotient.mk _ M) z = 0 := by
    rw [Quotient.out_eq C.val]
    exact hz
  obtain ⟨w⟩ := (levelSixDeterminantDiagonalFactor_mk_eq_zero_iff hn M z).mp hz'
  obtain ⟨b, c, A, hdiag, hA⟩ := levelSixDiagonalFixedWitness_exists_twist hn M z w
  have hp := Nat.mul_pos (levelSixAtkinDegree_pos b c) hn
  have ha : A.realMatrix hp • z = z := (hA z).trans w.property
  have hf (τ : ℍ) : levelSixDeterminantDiagonalFactor hn C.val τ = levelSixAnalyticJ τ -
      levelSixAnalyticJ (A.realMatrix hp • τ) := by
    rw [levelSixDeterminantDiagonalFactor_out, hA,
      levelSixAnalyticJ_invariant w.val.property]
  have hc : A.matrix 1 0 ≠ 0 := by
    intro hc
    have hs := A.eq_smul_one_of_fixed_of_lowerLeft_eq_zero hp z ha hc
    apply C.property
    funext τ
    rw [hf, A.realMatrix_smul_eq_self_of_eq_smul_one hp _ hs τ, sub_self]
    rfl
  obtain ⟨d, r, β, E, hd', hD, he, hmat, hact⟩ := A.exists_normalized_elliptic_of_fixed hp z ha hc
  have hde : ∀ i : Fin 2, (levelSixAtkinDegree b c : ℤ) ∣ E.matrix i i := by
    intro i
    rcases hmat with hmat | hmat
    · rw [hmat]
      exact hdiag i
    · rw [hmat, Matrix.neg_apply]
      exact dvd_neg.mpr (hdiag i)
  obtain ⟨hr₀, hr₁⟩ := (E.twist_diag_dvd_iff hD _).mp hde
  exact ⟨b, c, d, r, β, E, hd', hD, he, hr₀, hr₁, fun τ ↦ by rw [hf, hact]⟩

/-- Every nonzero factor vanishing at a split CM point is simple there,
even when the fixed matrix comes from a nonordinary Atkin–Lehner branch. -/
theorem analyticOrderAt_levelSixMovingDeterminantCoset_split {d : ℕ} (hn : 0 < n)
    (C : LevelSixMovingDeterminantCoset hn) (hd : 0 < d) (hds : d ≡ 23 [MOD 24])
    (Q : LevelSixCMForm d) (hz : levelSixDeterminantDiagonalFactor hn C.val (Q.point hd) = 0) :
    analyticOrderAt (fun w : ℂ ↦ levelSixDeterminantDiagonalFactor hn C.val (ofComplex w))
      (Q.point hd : ℂ) = 1 := by
  let z := Q.point hd
  obtain ⟨b, c, d', r, β, E, hd', hD, he, _, _, hf⟩ :=
    levelSixMovingDeterminantCoset_exists_elliptic_of_zero hn C z hz
  have hp := Nat.mul_pos (levelSixAtkinDegree_pos b c) hn
  have hfix := (E.realMatrix_smul_eq_self_iff hd' hD hp z).mpr he
  simp_rw [hf]
  apply (analyticAt_split_diagonalFactor E hp z hfix).analyticOrderAt_eq_one_of_zero_deriv_ne_zero
  · simp only [ofComplex_apply, hfix, sub_self]
  · exact (deriv_levelSixDiagonalFactor_ne_zero_iff hp E z hfix).mpr
      (deriv_levelSixAnalyticJ_ne_zero_split_CM hd hds Q)

end NewmanParity
