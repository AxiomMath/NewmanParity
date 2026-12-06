module

public import NewmanParity.LevelSixDeterminantTwists
import all NewmanParity.LevelSixDeterminantCosets
import all NewmanParity.LevelSixDeterminantDiagonal
import all NewmanParity.LevelSixProjectiveCosets
import Mathlib.Tactic.FinCases

/-!
# Invariance of the diagonal product under the extended level-six group

The actual integral determinant correspondence is stable under right
multiplication by `Γ₀(6)` and conjugation by each Atkin–Lehner generator.
These operations permute the ordinary left cosets and the moving subset.
Consequently the reduced diagonal product is genuinely invariant under
`Γ₀*(6)`, without any assertion of a cusp expansion yet.
-/

public section

open Matrix UpperHalfPlane
open scoped MatrixGroups BigOperators

namespace NewmanParity

private def gammaDeterminantOne (g : CongruenceSubgroup.Gamma0 6) :
    LevelSixDeterminantMatrix 1 :=
  ⟨g.val, g.val.det_coe, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    (CongruenceSubgroup.Gamma0_mem.mp g.property)⟩

private def determinantOneGamma (A : LevelSixDeterminantMatrix 1) : CongruenceSubgroup.Gamma0 6 :=
  ⟨⟨A.matrix, A.determinant⟩, CongruenceSubgroup.Gamma0_mem.mpr
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr A.level)⟩

private def gammaRightMultiply {n : ℕ} (g : CongruenceSubgroup.Gamma0 6)
    (M : LevelSixDeterminantMatrix n) : LevelSixDeterminantMatrix n :=
  ⟨(M.mul (gammaDeterminantOne g)).matrix,
    by simpa only [mul_one] using (M.mul (gammaDeterminantOne g)).determinant,
    (M.mul (gammaDeterminantOne g)).level⟩

private theorem gammaRightMultiply_smul {n : ℕ} (g h : CongruenceSubgroup.Gamma0 6)
    (M : LevelSixDeterminantMatrix n) :
    gammaRightMultiply g (h • M) = h • gammaRightMultiply g M := by
  apply LevelSixDeterminantMatrix.ext
  simp only [gammaRightMultiply, LevelSixDeterminantMatrix.smul_matrix,
    LevelSixDeterminantMatrix.mul, gammaDeterminantOne]
  exact Matrix.mul_assoc _ _ _

private theorem gammaRightMultiply_inverse {n : ℕ} (g : CongruenceSubgroup.Gamma0 6)
    (M : LevelSixDeterminantMatrix n) : gammaRightMultiply g⁻¹ (gammaRightMultiply g M) = M := by
  apply LevelSixDeterminantMatrix.ext
  change M.matrix * (g.val : Matrix (Fin 2) (Fin 2) ℤ) *
    ((g.val⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = M.matrix
  rw [Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
    Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one]

private def gammaCosetRightEquiv {n : ℕ} (g : CongruenceSubgroup.Gamma0 6) :
    LevelSixDeterminantCoset n ≃ LevelSixDeterminantCoset n := by
  let f (g : CongruenceSubgroup.Gamma0 6) : LevelSixDeterminantCoset n →
      LevelSixDeterminantCoset n :=
    Quotient.map (gammaRightMultiply g) (by
      rintro M N ⟨h, hMN⟩
      change h • N = M at hMN
      refine ⟨h, ?_⟩
      change h • gammaRightMultiply g N = gammaRightMultiply g M
      rw [← gammaRightMultiply_smul, hMN])
  refine ⟨f g, f g⁻¹, ?_, ?_⟩
  · intro C
    refine Quotient.inductionOn C fun M ↦ ?_
    change Quotient.mk _ (gammaRightMultiply g⁻¹ (gammaRightMultiply g M)) = Quotient.mk _ M
    rw [gammaRightMultiply_inverse]
  · intro C
    refine Quotient.inductionOn C fun M ↦ ?_
    change Quotient.mk _ (gammaRightMultiply g (gammaRightMultiply g⁻¹ M)) = Quotient.mk _ M
    have h := gammaRightMultiply_inverse g⁻¹ M
    simp only [inv_inv] at h
    rw [h]

private theorem gammaRightMultiply_realMatrix_smul {n : ℕ} (hn : 0 < n)
    (g : CongruenceSubgroup.Gamma0 6) (M : LevelSixDeterminantMatrix n) (z : ℍ) :
    (gammaRightMultiply g M).realMatrix hn • z = M.realMatrix hn • (g : SL(2, ℤ)) • z := by
  change _ = M.realMatrix hn • (Matrix.SpecialLinearGroup.mapGL ℝ g.val • z)
  rw [← mul_smul]
  congr 1
  apply Units.ext
  change (Int.castRingHom ℝ).mapMatrix (M.matrix * (g.val : Matrix (Fin 2) (Fin 2) ℤ)) = _
  rw [map_mul]
  rfl

private theorem diagonalFactor_gammaRight {n : ℕ} (hn : 0 < n)
    (g : CongruenceSubgroup.Gamma0 6) (C : LevelSixDeterminantCoset n) (z : ℍ) :
    levelSixDeterminantDiagonalFactor hn C (levelSixGammaPerm g z) =
      levelSixDeterminantDiagonalFactor hn (gammaCosetRightEquiv g C) z := by
  refine Quotient.inductionOn C fun M ↦ ?_
  change levelSixDeterminantDiagonalFactor hn (Quotient.mk _ M) (levelSixGammaPerm g z) =
    levelSixDeterminantDiagonalFactor hn (Quotient.mk _ (gammaRightMultiply g M)) z
  rw [levelSixDeterminantDiagonalFactor_mk, levelSixDeterminantDiagonalFactor_mk,
    levelSixAnalyticJ_invariant (levelSixGammaPerm_mem g), levelSixGammaPerm_apply,
    gammaRightMultiply_realMatrix_smul]

private abbrev genDegree (p : Bool) := levelSixAtkinDegree (!p) p

private abbrev genMatrix (p : Bool) := levelSixAtkinIntegral (!p) p

private theorem genDegree_pos (p : Bool) : 0 < genDegree p := levelSixAtkinDegree_pos (!p) p

private theorem genMatrix_sq (p : Bool) :
    (genMatrix p).matrix * (genMatrix p).matrix = -(genDegree p : ℤ) • 1 := by
  cases p
  · change (!![2, -1; 6, -2] : Matrix (Fin 2) (Fin 2) ℤ) * !![2, -1; 6, -2] = (-2 : ℤ) • 1
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  · change (!![3, -2; 6, -3] : Matrix (Fin 2) (Fin 2) ℤ) * !![3, -2; 6, -3] = (-3 : ℤ) • 1
    ext i j
    fin_cases i <;> fin_cases j <;> decide

private theorem genMatrix_act (p : Bool) (z : ℍ) :
    (genMatrix p).realMatrix (genDegree_pos p) • z = levelSixAtkinPerm p z := by
  rw [levelSixAtkinIntegral_realMatrix_smul]
  cases p <;> simp [levelSixAtkinRepresentative, optionalAtkin]

private def atkinRightProduct {n : ℕ} (p : Bool) (M : LevelSixDeterminantMatrix n) :
    LevelSixDeterminantMatrix (genDegree p * n) :=
  ⟨(M.mul (genMatrix p)).matrix, by
    rw [LevelSixDeterminantMatrix.mul, Matrix.det_mul, M.determinant, (genMatrix p).determinant,
      Nat.cast_mul, mul_comm], (M.mul (genMatrix p)).level⟩

private theorem atkinRightProduct_diag {n : ℕ} (p : Bool) (M : LevelSixDeterminantMatrix n)
    (i : Fin 2) : (genDegree p : ℤ) ∣ (atkinRightProduct p M).matrix i i := by
  have hW := (levelSixAtkinDegree_dvd_six (!p) p).trans (genMatrix p).level
  have hM := (levelSixAtkinDegree_dvd_six (!p) p).trans M.level
  change (genDegree p : ℤ) ∣ (M.matrix * (genMatrix p).matrix) i i
  fin_cases i <;> simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue]
  · exact dvd_add (dvd_mul_of_dvd_right (levelSixAtkinIntegral_diag_dvd (!p) p 0) _)
      (dvd_mul_of_dvd_right hW _)
  · exact dvd_add (dvd_mul_of_dvd_left hM _)
      (dvd_mul_of_dvd_right (levelSixAtkinIntegral_diag_dvd (!p) p 1) _)

/-- Conjugation by the actual degree-two or degree-three Atkin–Lehner
matrix preserves the integral level-six determinant correspondence. -/
noncomputable def LevelSixDeterminantMatrix.atkinConj {n : ℕ} (p : Bool)
    (M : LevelSixDeterminantMatrix n) : LevelSixDeterminantMatrix n :=
  Classical.choose (levelSixAtkinIntegral_exists_mul (!p) p (atkinRightProduct p M)
    (atkinRightProduct_diag p M))

private theorem atkinConj_spec {n : ℕ} (p : Bool) (M : LevelSixDeterminantMatrix n) :
    (genMatrix p).matrix * (M.atkinConj p).matrix = M.matrix * (genMatrix p).matrix :=
  congrArg LevelSixDeterminantMatrix.matrix (Classical.choose_spec
    (levelSixAtkinIntegral_exists_mul (!p) p (atkinRightProduct p M) (atkinRightProduct_diag p M)))

/-- Matrix equality for actual integral Atkin–Lehner conjugation. -/
theorem LevelSixDeterminantMatrix.atkinConj_matrix {n : ℕ} (p : Bool)
    (M : LevelSixDeterminantMatrix n) :
    (levelSixAtkinIntegral (!p) p).matrix * (M.atkinConj p).matrix =
      M.matrix * (levelSixAtkinIntegral (!p) p).matrix := atkinConj_spec p M

private theorem atkinLeftMatrix_mul_injective (p : Bool) :
    Function.Injective (fun A : Matrix (Fin 2) (Fin 2) ℤ ↦ (genMatrix p).matrix * A) := by
  intro A B h
  have he : (genDegree p : ℤ) ≠ 0 := by
    exact_mod_cast (genDegree_pos p).ne'
  let W := (genMatrix p).matrix
  have hw : W.det = (genDegree p : ℤ) := (genMatrix p).determinant
  have hh := congrArg (W.adjugate * ·) h
  change W.adjugate * (W * A) = W.adjugate * (W * B) at hh
  simp only [← Matrix.mul_assoc, Matrix.adjugate_mul, hw, Matrix.smul_mul, Matrix.one_mul] at hh
  ext i j
  exact mul_left_cancel₀ he (congrArg (fun X : Matrix (Fin 2) (Fin 2) ℤ ↦ X i j) hh)

private theorem atkinConj_involutive {n : ℕ} (p : Bool) (M : LevelSixDeterminantMatrix n) :
    (M.atkinConj p).atkinConj p = M := by
  apply LevelSixDeterminantMatrix.ext
  apply atkinLeftMatrix_mul_injective p
  apply atkinLeftMatrix_mul_injective p
  let W := (genMatrix p).matrix
  change W * (W * ((M.atkinConj p).atkinConj p).matrix) = W * (W * M.matrix)
  have h₁ : W * (M.atkinConj p).matrix = M.matrix * W := atkinConj_spec p M
  have h₂ : W * ((M.atkinConj p).atkinConj p).matrix = (M.atkinConj p).matrix * W :=
    atkinConj_spec p (M.atkinConj p)
  have hW : W * W = -(genDegree p : ℤ) • 1 := genMatrix_sq p
  calc
    _ = W * ((M.atkinConj p).matrix * W) := congrArg (W * ·) h₂
    _ = (W * (M.atkinConj p).matrix) * W := (Matrix.mul_assoc ..).symm
    _ = (M.matrix * W) * W := congrArg (· * W) h₁
    _ = M.matrix * (W * W) := Matrix.mul_assoc ..
    _ = (W * W) * M.matrix := by
      rw [hW, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
    _ = W * (W * M.matrix) := Matrix.mul_assoc ..

private theorem atkinConj_smul {n : ℕ} (p : Bool) (g : CongruenceSubgroup.Gamma0 6)
    (M : LevelSixDeterminantMatrix n) : ∃ h : CongruenceSubgroup.Gamma0 6,
      (g • M).atkinConj p = h • M.atkinConj p := by
  let G := gammaDeterminantOne g
  refine ⟨determinantOneGamma (G.atkinConj p), LevelSixDeterminantMatrix.ext ?_⟩
  apply atkinLeftMatrix_mul_injective p
  change (genMatrix p).matrix * ((g • M).atkinConj p).matrix =
    (genMatrix p).matrix * ((G.atkinConj p).matrix * (M.atkinConj p).matrix)
  rw [atkinConj_spec, ← Matrix.mul_assoc, atkinConj_spec, Matrix.mul_assoc, atkinConj_spec,
    ← Matrix.mul_assoc, LevelSixDeterminantMatrix.smul_matrix]
  rfl

private noncomputable def atkinCosetEquiv {n : ℕ} (p : Bool) :
    LevelSixDeterminantCoset n ≃ LevelSixDeterminantCoset n := by
  let f : LevelSixDeterminantCoset n → LevelSixDeterminantCoset n :=
    Quotient.map (LevelSixDeterminantMatrix.atkinConj p) (by
      rintro M N ⟨g, hg⟩
      obtain ⟨h, hh⟩ := atkinConj_smul p g N
      change g • N = M at hg
      refine ⟨h, ?_⟩
      change h • N.atkinConj p = M.atkinConj p
      rw [← hh, hg])
  have hi : Function.Involutive f := by
    intro C
    refine Quotient.inductionOn C fun M ↦ ?_
    change Quotient.mk _ ((M.atkinConj p).atkinConj p) = Quotient.mk _ M
    rw [atkinConj_involutive]
  exact ⟨f, f, hi, hi⟩

private theorem atkinConj_act {n : ℕ} (hn : 0 < n) (p : Bool)
    (M : LevelSixDeterminantMatrix n) (z : ℍ) :
    M.realMatrix hn • levelSixAtkinPerm p z =
      levelSixAtkinPerm p ((M.atkinConj p).realMatrix hn • z) := by
  rw [← genMatrix_act, ← genMatrix_act, ← LevelSixDeterminantMatrix.realMatrix_mul_smul hn
    (genDegree_pos p), ← LevelSixDeterminantMatrix.realMatrix_mul_smul (genDegree_pos p) hn]
  congr 1
  apply Units.ext
  exact congrArg ((Int.castRingHom ℝ).mapMatrix) (atkinConj_spec p M).symm

private theorem diagonalFactor_atkin {n : ℕ} (hn : 0 < n)
    (p : Bool) (C : LevelSixDeterminantCoset n) (z : ℍ) :
    levelSixDeterminantDiagonalFactor hn C (levelSixAtkinPerm p z) =
      levelSixDeterminantDiagonalFactor hn (atkinCosetEquiv p C) z := by
  refine Quotient.inductionOn C fun M ↦ ?_
  change levelSixDeterminantDiagonalFactor hn (Quotient.mk _ M) (levelSixAtkinPerm p z) =
    levelSixDeterminantDiagonalFactor hn (Quotient.mk _ (M.atkinConj p)) z
  rw [levelSixDeterminantDiagonalFactor_mk, levelSixDeterminantDiagonalFactor_mk,
    atkinConj_act, levelSixAnalyticJ_invariant (levelSixAtkinPerm_mem p),
    levelSixAnalyticJ_invariant (levelSixAtkinPerm_mem p)]

private theorem diagonalProduct_invariant_of_coset_equiv {n : ℕ} (hn : 0 < n)
    (g : Equiv.Perm ℍ) (e : LevelSixDeterminantCoset n ≃ LevelSixDeterminantCoset n)
    (he : ∀ C z, levelSixDeterminantDiagonalFactor hn C (g z) =
      levelSixDeterminantDiagonalFactor hn (e C) z) (z : ℍ) :
    levelSixDeterminantDiagonalProduct hn (g z) = levelSixDeterminantDiagonalProduct hn z := by
  classical
  let : Finite (LevelSixDeterminantCoset n) := finite_levelSixDeterminantCoset hn
  let : Fintype (LevelSixMovingDeterminantCoset hn) := Fintype.ofFinite _
  have hzero (C : LevelSixDeterminantCoset n) :
      levelSixDeterminantDiagonalFactor hn C = 0 ↔
        levelSixDeterminantDiagonalFactor hn (e C) = 0 := by
    constructor
    · intro h
      funext w
      rw [← he, h]
      rfl
    · intro h
      funext w
      obtain ⟨w', rfl⟩ := g.surjective w
      rw [he, h]
      rfl
  let E : LevelSixMovingDeterminantCoset hn ≃ LevelSixMovingDeterminantCoset hn :=
    e.subtypeEquiv (fun C ↦ not_congr (hzero C))
  exact Fintype.prod_equiv E (fun C ↦ levelSixDeterminantDiagonalFactor hn C.val (g z))
    (fun C ↦ levelSixDeterminantDiagonalFactor hn C.val z) (fun C ↦ he C.val z)

/-- The full reduced diagonal product is invariant under the genuine
extended projective group at level six. -/
theorem levelSixDeterminantDiagonalProduct_invariant {n : ℕ} (hn : 0 < n)
    (g : levelSixProjectiveGroup) (z : ℍ) :
    levelSixDeterminantDiagonalProduct hn (g.val z) = levelSixDeterminantDiagonalProduct hn z := by
  obtain ⟨γ, b, c, hγ⟩ := levelSixProjectiveGroup_normalForm g.property
  rw [hγ, Equiv.Perm.mul_apply,
    diagonalProduct_invariant_of_coset_equiv hn (levelSixGammaPerm γ) (gammaCosetRightEquiv γ)
      (diagonalFactor_gammaRight hn γ)]
  have hAtkin (p : Bool) (w : ℍ) :
      levelSixDeterminantDiagonalProduct hn (levelSixAtkinPerm p w) =
        levelSixDeterminantDiagonalProduct hn w :=
    diagonalProduct_invariant_of_coset_equiv hn (levelSixAtkinPerm p) (atkinCosetEquiv p)
      (diagonalFactor_atkin hn p) w
  cases b <;> cases c <;> simp [levelSixAtkinRepresentative, optionalAtkin, hAtkin]

end NewmanParity
