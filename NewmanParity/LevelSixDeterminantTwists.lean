module

public import NewmanParity.LevelSixDeterminantDiagonal
import all NewmanParity.LevelSixCMOrbits
import all NewmanParity.LevelSixProjectiveCosets
import all NewmanParity.LevelSixDeterminantCosets
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The four integral twists of the diagonal correspondence

The ordered Atkin–Lehner representatives have determinant `e = 1, 2,
3, 6`. Composing a representative of determinant `n` with an extended
transformation of degree `e` gives a raw integral matrix of determinant
`en`. Its lower-left entry is divisible by six and its two diagonal
entries are divisible by `e`.
-/

public section

open Matrix UpperHalfPlane
open scoped MatrixGroups

namespace NewmanParity

/-- Products in the integral level-six order, with determinant grading. -/
@[expose] def LevelSixDeterminantMatrix.mul {n m : ℕ}
    (A : LevelSixDeterminantMatrix n) (B : LevelSixDeterminantMatrix m) :
    LevelSixDeterminantMatrix (n * m) := by
  refine ⟨A.matrix * B.matrix, ?_, ?_⟩
  · rw [Matrix.det_mul, A.determinant, B.determinant, Nat.cast_mul]
  · rw [Matrix.mul_apply, Fin.sum_univ_two]
    exact dvd_add (dvd_mul_of_dvd_left A.level _) (dvd_mul_of_dvd_right B.level _)

/-- The product has the composed real Möbius action. -/
theorem LevelSixDeterminantMatrix.realMatrix_mul_smul {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (A : LevelSixDeterminantMatrix n) (B : LevelSixDeterminantMatrix m) (z : ℍ) :
    (A.mul B).realMatrix (Nat.mul_pos hn hm) • z = A.realMatrix hn • (B.realMatrix hm • z) := by
  rw [← mul_smul]
  congr 1
  apply Units.ext
  change (Int.castRingHom ℝ).mapMatrix (A.matrix * B.matrix) =
    (Int.castRingHom ℝ).mapMatrix A.matrix * (Int.castRingHom ℝ).mapMatrix B.matrix
  exact map_mul _ _ _

/-- The determinant degree of the ordered Atkin–Lehner branch. -/
@[expose] def levelSixAtkinDegree (atTwo atThree : Bool) : ℕ :=
  (if atTwo then 2 else 1) * (if atThree then 3 else 1)

theorem levelSixAtkinDegree_pos (b c : Bool) : 0 < levelSixAtkinDegree b c := by
  cases b <;> cases c <;> decide

theorem levelSixAtkinDegree_dvd_six (b c : Bool) : (levelSixAtkinDegree b c : ℤ) ∣ 6 := by
  cases b <;> cases c <;> decide

/-- The integral matrices giving exactly the chosen ordered projective representatives. -/
@[expose] def levelSixAtkinIntegral (b c : Bool) :
    LevelSixDeterminantMatrix (levelSixAtkinDegree b c) := by
  cases b <;> cases c
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨!![3, -2; 6, -3], by decide, by decide⟩
  · exact ⟨!![2, -1; 6, -2], by decide, by decide⟩
  · exact ⟨!![0, -1; 6, -6], by decide, by decide⟩

theorem levelSixAtkinIntegral_diag_dvd (b c : Bool) (i : Fin 2) :
    (levelSixAtkinDegree b c : ℤ) ∣ (levelSixAtkinIntegral b c).matrix i i := by
  cases b <;> cases c <;> fin_cases i <;> decide

private theorem degreeTwo_realMatrix :
    (levelSixAtkinIntegral true false).realMatrix (levelSixAtkinDegree_pos true false) =
      levelSixW₂Matrix := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [levelSixAtkinIntegral,
    LevelSixDeterminantMatrix.realMatrix, levelSixW₂Matrix]

private theorem degreeThree_realMatrix :
    (levelSixAtkinIntegral false true).realMatrix (levelSixAtkinDegree_pos false true) =
      levelSixW₃Matrix := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [levelSixAtkinIntegral,
    LevelSixDeterminantMatrix.realMatrix, levelSixW₃Matrix]

/-- The actual fractional linear action of each raw integral representative is
its original extended action. -/
theorem levelSixAtkinIntegral_realMatrix_smul (b c : Bool) (z : ℍ) :
    (levelSixAtkinIntegral b c).realMatrix (levelSixAtkinDegree_pos b c) • z =
      levelSixAtkinRepresentative b c z := by
  cases b <;> cases c
  · rw [levelSixAtkinRepresentative_zero, Equiv.Perm.one_apply]
    have h : (levelSixAtkinIntegral false false).realMatrix
        (levelSixAtkinDegree_pos false false) = 1 := by
      apply Matrix.GeneralLinearGroup.ext
      intro i j
      fin_cases i <;> fin_cases j <;> norm_num [LevelSixDeterminantMatrix.realMatrix,
        levelSixAtkinIntegral, Matrix.one_apply]
    rw [h, one_smul]
  · rw [degreeThree_realMatrix]
    rfl
  · rw [degreeTwo_realMatrix]
    rfl
  · have h : (levelSixAtkinIntegral true true).realMatrix
        (levelSixAtkinDegree_pos true true) = levelSixW₂Matrix * levelSixW₃Matrix := by
      apply Matrix.GeneralLinearGroup.ext
      intro i j
      fin_cases i <;> fin_cases j <;> norm_num [LevelSixDeterminantMatrix.realMatrix,
        levelSixAtkinIntegral, levelSixW₂Matrix, levelSixW₃Matrix,
        Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    rw [h, mul_smul]
    rfl

/-- Diagonal divisibility by `e` survives left multiplication by `Γ₀(6)`
and right multiplication by another integral level-six matrix. -/
theorem levelSixAtkinTwist_diag_dvd {n : ℕ} (M : LevelSixDeterminantMatrix n)
    (g : CongruenceSubgroup.Gamma0 6) (b c : Bool) (i : Fin 2) :
    (levelSixAtkinDegree b c : ℤ) ∣ (g • ((levelSixAtkinIntegral b c).mul M)).matrix i i := by
  let W := levelSixAtkinIntegral b c
  let e := (levelSixAtkinDegree b c : ℤ)
  have hG : e ∣ (g : SL(2, ℤ)) 1 0 := (levelSixAtkinDegree_dvd_six b c).trans
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (CongruenceSubgroup.Gamma0_mem.mp g.property))
  have hM : e ∣ M.matrix 1 0 := (levelSixAtkinDegree_dvd_six b c).trans M.level
  have hW : e ∣ W.matrix 1 0 := (levelSixAtkinDegree_dvd_six b c).trans W.level
  have h₀ : e ∣ W.matrix 0 0 := levelSixAtkinIntegral_diag_dvd b c 0
  have h₁ : e ∣ W.matrix 1 1 := levelSixAtkinIntegral_diag_dvd b c 1
  rw [LevelSixDeterminantMatrix.smul_matrix]
  change e ∣ ((g.val : Matrix (Fin 2) (Fin 2) ℤ) * (W.matrix * M.matrix)) i i
  fin_cases i <;> simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue]
  · exact dvd_add (dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_left h₀ _)
      (dvd_mul_of_dvd_right hM _)) _) (dvd_mul_of_dvd_right
        (dvd_add (dvd_mul_of_dvd_left hW _) (dvd_mul_of_dvd_right hM _)) _)
  · exact dvd_add (dvd_mul_of_dvd_left hG _) (dvd_mul_of_dvd_right
      (dvd_add (dvd_mul_of_dvd_left hW _) (dvd_mul_of_dvd_left h₁ _)) _)

/-- Conversely, any integral matrix of degree `en`, with lower-left entry
divisible by six and diagonals divisible by `e`, is `W_e` times an
integral level-six determinant-`n` representative. -/
theorem levelSixAtkinIntegral_exists_mul {n : ℕ} (b c : Bool)
    (A : LevelSixDeterminantMatrix (levelSixAtkinDegree b c * n))
    (hA : ∀ i : Fin 2, (levelSixAtkinDegree b c : ℤ) ∣ A.matrix i i) :
    ∃ M : LevelSixDeterminantMatrix n, (levelSixAtkinIntegral b c).mul M = A := by
  classical
  let W := levelSixAtkinIntegral b c
  let e : ℤ := (levelSixAtkinDegree b c : ℤ)
  have he : e ≠ 0 := by
    change ((levelSixAtkinDegree b c : ℕ) : ℤ) ≠ 0
    exact_mod_cast (levelSixAtkinDegree_pos b c).ne'
  have ha₀ : e ∣ A.matrix 0 0 := hA 0
  have ha₁ : e ∣ A.matrix 1 1 := hA 1
  have ha₂ : e ∣ A.matrix 1 0 := (levelSixAtkinDegree_dvd_six b c).trans A.level
  have hw₀ : e ∣ W.matrix 0 0 := levelSixAtkinIntegral_diag_dvd b c 0
  have hw₁ : e ∣ W.matrix 1 1 := levelSixAtkinIntegral_diag_dvd b c 1
  have hw₂ : e ∣ W.matrix 1 0 := (levelSixAtkinDegree_dvd_six b c).trans W.level
  have hm (i j : Fin 2) : e ∣ (W.matrix.adjugate * A.matrix) i j := by
    rw [Matrix.adjugate_fin_two]
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue]
    · exact dvd_add (dvd_mul_of_dvd_left hw₁ _) (dvd_mul_of_dvd_right ha₂ _)
    · exact dvd_add (dvd_mul_of_dvd_left hw₁ _) (dvd_mul_of_dvd_right ha₁ _)
    · exact dvd_add (dvd_mul_of_dvd_left (dvd_neg.mpr hw₂) _) (dvd_mul_of_dvd_left hw₀ _)
    · exact dvd_add (dvd_mul_of_dvd_left (dvd_neg.mpr hw₂) _) (dvd_mul_of_dvd_left hw₀ _)
  choose C hC using hm
  let D : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of C
  have hD : W.matrix.adjugate * A.matrix = e • D := by
    ext i j
    exact hC i j
  have hWD : W.matrix * D = A.matrix := by
    have hh : e • (W.matrix * D) = e • A.matrix := by
      rw [← Matrix.mul_smul, ← hD, ← Matrix.mul_assoc, Matrix.mul_adjugate,
        W.determinant, Matrix.smul_mul, Matrix.one_mul]
    ext i j
    exact mul_left_cancel₀ he (congrArg (fun X : Matrix (Fin 2) (Fin 2) ℤ ↦ X i j) hh)
  have hd : D.det = n := by
    have h := congrArg Matrix.det hWD
    rw [Matrix.det_mul, W.determinant, A.determinant, Nat.cast_mul] at h
    exact mul_left_cancel₀ he h
  have hl : (6 : ℤ) ∣ D 1 0 := by
    have hk : e * 6 ∣ (W.matrix.adjugate * A.matrix) 1 0 := by
      obtain ⟨a, ha⟩ := ha₀
      obtain ⟨v, hv⟩ := W.level
      obtain ⟨w, hw⟩ := hw₀
      obtain ⟨u, hu⟩ := A.level
      use -v * a + w * u
      rw [Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
      change -W.matrix 1 0 * A.matrix 0 0 + W.matrix 0 0 * A.matrix 1 0 = _
      rw [ha, hv, hw, hu]
      ring
    obtain ⟨k, hk⟩ := hk
    rw [hD] at hk
    change e * D 1 0 = e * 6 * k at hk
    exact ⟨k, mul_left_cancel₀ he (by simpa only [mul_assoc] using hk)⟩
  exact ⟨⟨D, hd, hl⟩, LevelSixDeterminantMatrix.ext hWD⟩

/-- Every extended witness is represented by a raw matrix of the correct
twisted degree, and the equality is of the full fractional linear actions. -/
theorem levelSixDiagonalFixedWitness_exists_twist {n : ℕ} (hn : 0 < n)
    (M : LevelSixDeterminantMatrix n) (z : ℍ) (w : LevelSixDiagonalFixedWitness hn M z) :
    ∃ (b c : Bool) (A : LevelSixDeterminantMatrix (levelSixAtkinDegree b c * n)),
      (∀ i : Fin 2, (levelSixAtkinDegree b c : ℤ) ∣ A.matrix i i) ∧
      (∀ τ : ℍ, A.realMatrix (Nat.mul_pos (levelSixAtkinDegree_pos b c) hn) • τ =
        w.val.val (M.realMatrix hn • τ)) := by
  obtain ⟨g, b, c, hg⟩ := levelSixProjectiveGroup_normalForm w.val.property
  refine ⟨b, c, g • (levelSixAtkinIntegral b c).mul M,
    levelSixAtkinTwist_diag_dvd M g b c, ?_⟩
  intro τ
  rw [LevelSixDeterminantMatrix.realMatrix_smul_smul,
    LevelSixDeterminantMatrix.realMatrix_mul_smul (levelSixAtkinDegree_pos b c) hn,
    levelSixAtkinIntegral_realMatrix_smul,
    hg, Equiv.Perm.mul_apply, levelSixGammaPerm_apply]

end NewmanParity
