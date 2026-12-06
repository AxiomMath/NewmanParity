module

public import NewmanParity.LevelSixFixedMobius
import all NewmanParity.LevelSixTwistFixedForms
import all NewmanParity.LevelSixDeterminantCosets
import Mathlib.Data.Rat.Squarefree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# Positive integral normalization of a fixed projective transformation

The lower-left entry supplies the scale comparison of any two projectively
identical matrices fixing a point. For the four twisted determinants, their
squarefree degrees then distinguish the branches, and positivity of the
lower-left entry removes the remaining overall sign.
-/

public section

open Complex Filter Matrix UpperHalfPlane Set Topology
open scoped MatrixGroups ComplexConjugate

namespace NewmanParity

private theorem LevelSixDeterminantMatrix.realMatrix_det_pos {n : ℕ}
    (A : LevelSixDeterminantMatrix n) (hn : 0 < n) : 0 < (A.realMatrix hn).det.val := by
  rw [A.realMatrix_det]
  exact_mod_cast hn

private theorem LevelSixDeterminantMatrix.realMatrix_denom {n : ℕ}
    (A : LevelSixDeterminantMatrix n) (hn : 0 < n) (w : ℂ) :
    denom (A.realMatrix hn) w = (A.matrix 1 0 : ℂ) * w + (A.matrix 1 1 : ℂ) := by
  change (((A.matrix 1 0 : ℝ) : ℂ) * w + ((A.matrix 1 1 : ℝ) : ℂ)) = _
  push_cast
  rfl

/-- Two integral matrices inducing the same projective action at a shared
fixed point have the same entries after scaling by the opposite lower-left
entry. No determinant or primitivity normalization is imposed here. -/
theorem LevelSixDeterminantMatrix.lowerLeft_smul_eq_of_same_fixed_action {n m : ℕ}
    (A : LevelSixDeterminantMatrix n) (B : LevelSixDeterminantMatrix m)
    (hn : 0 < n) (hm : 0 < m) (z : ℍ) (hAz : A.realMatrix hn • z = z)
    (hBz : B.realMatrix hm • z = z)
    (he : ∀ w : ℍ, A.realMatrix hn • w = B.realMatrix hm • w) :
    B.matrix 1 0 • A.matrix = A.matrix 1 0 • B.matrix := by
  let P := A.realMatrix hn
  let Q := B.realMatrix hm
  let x : ℂ := z
  have h : realMobiusChart P =ᶠ[𝓝 x] realMobiusChart Q := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.coe_im_pos] with w hw
    let τ : ℍ := ⟨w, hw⟩
    change realMobiusChart P (τ : ℂ) = realMobiusChart Q (τ : ℂ)
    rw [realMobiusChart_coe (A.realMatrix_det_pos hn),
      realMobiusChart_coe (B.realMatrix_det_pos hm), he τ]
  have hmul := h.deriv_eq
  rw [(hasDerivAt_realMobiusChart_fixed P (A.realMatrix_det_pos hn) z hAz).deriv,
    (hasDerivAt_realMobiusChart_fixed Q (B.realMatrix_det_pos hm) z hBz).deriv] at hmul
  dsimp only [fixedMobiusMultiplier, P, Q] at hmul
  have he' := (div_eq_div_iff (UpperHalfPlane.denom_ne_zero P z)
    (UpperHalfPlane.denom_ne_zero Q z)).mp hmul
  rw [A.realMatrix_denom hn, A.realMatrix_denom hn, B.realMatrix_denom hm,
    B.realMatrix_denom hm] at he'
  have hx : x - conj x ≠ 0 := by
    intro hh
    have hi := congrArg Complex.im (sub_eq_zero.mp hh)
    rw [Complex.conj_im] at hi
    linarith [z.coe_im_pos]
  have hd : B.matrix 1 0 * A.matrix 1 1 = A.matrix 1 0 * B.matrix 1 1 := by
    have hh : (x - conj x) * ((B.matrix 1 0 : ℂ) * A.matrix 1 1 -
        (A.matrix 1 0 : ℂ) * B.matrix 1 1) = 0 := by
      linear_combination he'
    have hh' := sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hx)
    exact_mod_cast hh'
  obtain ⟨hA₀, hA₁⟩ := A.fixed_equations hn z hAz
  obtain ⟨hB₀, hB₁⟩ := B.fixed_equations hm z hBz
  have hd' : (B.matrix 1 0 : ℝ) * A.matrix 1 1 = (A.matrix 1 0 : ℝ) * B.matrix 1 1 := by
    exact_mod_cast hd
  have ha' : (B.matrix 1 0 : ℝ) * A.matrix 0 0 = (A.matrix 1 0 : ℝ) * B.matrix 0 0 := by
    linear_combination -(B.matrix 1 0 : ℝ) * hA₀ + (A.matrix 1 0 : ℝ) * hB₀ + hd'
  have hb' : (B.matrix 1 0 : ℝ) * A.matrix 0 1 = (A.matrix 1 0 : ℝ) * B.matrix 0 1 := by
    linear_combination -(B.matrix 1 0 : ℝ) * hA₁ + (A.matrix 1 0 : ℝ) * hB₁ + z.re * (hd' - ha')
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j
  · exact_mod_cast ha'
  · exact_mod_cast hb'
  · exact mul_comm _ _
  · exact hd

private theorem levelSixAtkinDegree_int_squarefree (b c : Bool) :
    Squarefree (levelSixAtkinDegree b c : ℤ) := by
  have h : Squarefree (6 : ℤ) := by
    rw [← Int.squarefree_natAbs]
    change Squarefree (2 * 3 : ℕ)
    exact Nat.squarefree_mul_iff.mpr
      ⟨by decide, (by decide : Nat.Prime 2).squarefree, (by decide : Nat.Prime 3).squarefree⟩
  exact h.squarefree_of_dvd (levelSixAtkinDegree_dvd_six b c)

/-- Two positive-lower-left fixed matrices from twisted branches inducing the
same action belong to exactly the same branch and have equal raw entries. -/
theorem levelSixAtkinBranch_eq_of_same_fixed_action {n : ℕ} (hn : 0 < n)
    {b c b' c' : Bool}
    (A : LevelSixDeterminantMatrix (levelSixAtkinDegree b c * n))
    (B : LevelSixDeterminantMatrix (levelSixAtkinDegree b' c' * n))
    (z : ℍ) (ha : 0 < A.matrix 1 0) (hb : 0 < B.matrix 1 0)
    (hAz : A.realMatrix (Nat.mul_pos (levelSixAtkinDegree_pos b c) hn) • z = z)
    (hBz : B.realMatrix (Nat.mul_pos (levelSixAtkinDegree_pos b' c') hn) • z = z)
    (he : ∀ w : ℍ, A.realMatrix (Nat.mul_pos (levelSixAtkinDegree_pos b c) hn) • w =
      B.realMatrix (Nat.mul_pos (levelSixAtkinDegree_pos b' c') hn) • w) :
    b = b' ∧ c = c' ∧ A.matrix = B.matrix := by
  have hscale := A.lowerLeft_smul_eq_of_same_fixed_action B _ _ z hAz hBz he
  have hd := congrArg Matrix.det hscale
  rw [Matrix.det_smul, Matrix.det_smul, Fintype.card_fin, A.determinant, B.determinant,
    Nat.cast_mul, Nat.cast_mul] at hd
  have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  have hsq : B.matrix 1 0 ^ 2 * (levelSixAtkinDegree b c : ℤ) =
      A.matrix 1 0 ^ 2 * (levelSixAtkinDegree b' c' : ℤ) := by
    apply mul_right_cancel₀ hn'
    simpa only [mul_assoc] using hd
  have hd' : (levelSixAtkinDegree b c : ℤ) = levelSixAtkinDegree b' c' := by
    apply Rat.sq_mul_squarefree_unique (levelSixAtkinDegree_int_squarefree b c)
      (levelSixAtkinDegree_int_squarefree b' c') (B.matrix 1 0 : ℚ) (A.matrix 1 0 : ℚ)
    · exact_mod_cast hb.ne'
    · exact_mod_cast hsq
  have hAB : A.matrix 1 0 = B.matrix 1 0 := by
    rw [← hd'] at hsq
    have hp : (levelSixAtkinDegree b c : ℤ) ≠ 0 := by
      exact_mod_cast (levelSixAtkinDegree_pos b c).ne'
    have ht := mul_right_cancel₀ hp hsq
    nlinarith [sq_nonneg (A.matrix 1 0 - B.matrix 1 0)]
  have hm : A.matrix = B.matrix := by
    rw [hAB] at hscale
    ext i j
    exact mul_left_cancel₀ hb.ne'
      (congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M i j) hscale)
  have hpair : (b, c) = (b', c') := by
    cases b <;> cases c <;> cases b' <;> cases c'
    all_goals first | rfl | norm_num [levelSixAtkinDegree] at hd'
  exact ⟨congrArg Prod.fst hpair, congrArg Prod.snd hpair, hm⟩

end NewmanParity
