module

public import NewmanParity.LevelSixProjectiveCosets
public import NewmanParity.LevelSixEllipticMatrices
import all NewmanParity.LevelSixEllipticMatrices

/-!
# Integral level-six determinant correspondences

Left multiplication by the ordinary level-six group acts on integral
matrices of determinant `n` whose lower-left entry is divisible by six.
For positive `n` there are finitely many left orbits: reduction of the
matrix entries modulo `6n` already separates left orbits in the sense
that equal reductions imply left equivalence. The set includes matrices
with content and includes determinants divisible by two or three.
-/

public section

open Matrix UpperHalfPlane
open scoped MatrixGroups

namespace NewmanParity

/-- The full positive determinant correspondence in the integral level-six order. -/
@[ext] structure LevelSixDeterminantMatrix (n : ℕ) where
  matrix : Matrix (Fin 2) (Fin 2) ℤ
  determinant : matrix.det = n
  level : (6 : ℤ) ∣ matrix 1 0

/-- Multiply a determinant representative on the left by a level-six integral matrix. -/
@[expose] def LevelSixDeterminantMatrix.leftMultiply {n : ℕ}
    (γ : CongruenceSubgroup.Gamma0 6) (M : LevelSixDeterminantMatrix n) :
    LevelSixDeterminantMatrix n := by
  let G : SL(2, ℤ) := γ
  refine ⟨(G : Matrix (Fin 2) (Fin 2) ℤ) * M.matrix, ?_, ?_⟩
  · rw [Matrix.det_mul, G.det_coe, one_mul, M.determinant]
  · have hG : (6 : ℤ) ∣ G 1 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
        (CongruenceSubgroup.Gamma0_mem.mp γ.property)
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    exact dvd_add (dvd_mul_of_dvd_left hG _) (dvd_mul_of_dvd_right M.level _)

instance (n : ℕ) :
    MulAction (CongruenceSubgroup.Gamma0 6) (LevelSixDeterminantMatrix n) where
  smul := LevelSixDeterminantMatrix.leftMultiply
  one_smul M := by
    apply LevelSixDeterminantMatrix.ext
    exact Matrix.one_mul _
  mul_smul γ δ M := by
    apply LevelSixDeterminantMatrix.ext
    change ((↑((γ * δ).val) : Matrix (Fin 2) (Fin 2) ℤ) * M.matrix) =
      (↑γ.val : Matrix (Fin 2) (Fin 2) ℤ) * ((↑δ.val : Matrix (Fin 2) (Fin 2) ℤ) * M.matrix)
    rw [Subgroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]

/-- The underlying action on matrices is left multiplication. -/
theorem LevelSixDeterminantMatrix.smul_matrix {n : ℕ} (γ : CongruenceSubgroup.Gamma0 6)
    (M : LevelSixDeterminantMatrix n) : (γ • M).matrix =
      (γ.val : Matrix (Fin 2) (Fin 2) ℤ) * M.matrix := rfl

/-- The ordinary left-coset set for the integral level-six correspondence. -/
abbrev LevelSixDeterminantCoset (n : ℕ) :=
  Quotient (MulAction.orbitRel (CongruenceSubgroup.Gamma0 6) (LevelSixDeterminantMatrix n))

private def LevelSixDeterminantMatrix.residues {n : ℕ} (M : LevelSixDeterminantMatrix n) :
    Matrix (Fin 2) (Fin 2) (ZMod (6 * n)) := fun i j ↦ (M.matrix i j : ZMod (6 * n))

/-- Entrywise congruence modulo `6n` is sufficient for membership in the same left orbit. -/
theorem LevelSixDeterminantMatrix.exists_smul_eq_of_residues_eq {n : ℕ} (hn : 0 < n)
    (A B : LevelSixDeterminantMatrix n)
    (h : ∀ i j, (A.matrix i j : ZMod (6 * n)) = (B.matrix i j : ZMod (6 * n))) :
    ∃ g : CongruenceSubgroup.Gamma0 6, g • A = B := by
  classical
  have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  have hm (i j : Fin 2) : ∃ c : ℤ,
      B.matrix i j - A.matrix i j = (6 * (n : ℤ)) * c := by
    have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (h i j)
    rw [Nat.cast_mul, Nat.cast_ofNat] at hd
    exact hd
  choose C hC using hm
  let D : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of C
  let G : Matrix (Fin 2) (Fin 2) ℤ := 1 + (6 : ℤ) • (D * A.matrix.adjugate)
  have hB : B.matrix = A.matrix + (6 * (n : ℤ)) • D := by
    ext i j
    have := hC i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    change B.matrix i j = A.matrix i j + (6 * (n : ℤ)) * C i j
    omega
  have hGA : G * A.matrix = B.matrix := by
    dsimp only [G]
    rw [add_mul, one_mul, Matrix.smul_mul, Matrix.mul_assoc,
      Matrix.adjugate_mul, A.determinant]
    rw [Matrix.mul_smul, mul_one, smul_smul, ← hB]
  have hGdet : G.det = 1 := by
    have hd := congrArg Matrix.det hGA
    rw [Matrix.det_mul, A.determinant, B.determinant] at hd
    exact mul_right_cancel₀ hn' (hd.trans (one_mul _).symm)
  have hGentry : (6 : ℤ) ∣ G 1 0 := by
    have he : G 1 0 = (6 : ℤ) * (D * A.matrix.adjugate) 1 0 := by
      change (1 : Matrix (Fin 2) (Fin 2) ℤ) 1 0 +
        (6 : ℤ) * (D * A.matrix.adjugate) 1 0 = _
      simp
    exact ⟨_, he⟩
  let Γ : SL(2, ℤ) := ⟨G, hGdet⟩
  have hΓ : Γ ∈ CongruenceSubgroup.Gamma0 6 :=
    CongruenceSubgroup.Gamma0_mem.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hGentry)
  exact ⟨⟨Γ, hΓ⟩, LevelSixDeterminantMatrix.ext hGA⟩

/-- The determinant correspondence has finitely many ordinary left cosets. -/
theorem finite_levelSixDeterminantCoset {n : ℕ} (hn : 0 < n) :
    Finite (LevelSixDeterminantCoset n) := by
  classical
  let : NeZero (6 * n) := ⟨Nat.mul_ne_zero (by decide) hn.ne'⟩
  let f : LevelSixDeterminantCoset n → Matrix (Fin 2) (Fin 2) (ZMod (6 * n)) :=
    fun x ↦ LevelSixDeterminantMatrix.residues (Quotient.out x)
  apply Finite.of_injective f
  intro x y hxy
  obtain ⟨g, hg⟩ := LevelSixDeterminantMatrix.exists_smul_eq_of_residues_eq hn
    (Quotient.out y) (Quotient.out x) (fun i j ↦ congrFun (congrFun hxy.symm i) j)
  rw [← Quotient.out_eq x, ← Quotient.out_eq y]
  exact Quotient.sound ⟨g, hg⟩

/-- The real general-linear matrix underlying a positive integral determinant representative. -/
noncomputable def LevelSixDeterminantMatrix.realMatrix {n : ℕ} (hn : 0 < n)
    (M : LevelSixDeterminantMatrix n) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero ((Int.castRingHom ℝ).mapMatrix M.matrix) (by
    rw [← RingHom.map_det, M.determinant]
    change (((n : ℤ) : ℝ)) ≠ 0
    exact_mod_cast hn.ne')

/-- The real determinant remains the original positive integer. -/
theorem LevelSixDeterminantMatrix.realMatrix_det {n : ℕ} (hn : 0 < n)
    (M : LevelSixDeterminantMatrix n) : (M.realMatrix hn).det.val = (n : ℝ) := by
  change ((Int.castRingHom ℝ).mapMatrix M.matrix).det = (n : ℝ)
  rw [← RingHom.map_det, M.determinant]
  exact Int.cast_natCast _

/-- The action of a left-multiplied representative is the composition of
its actual Möbius transformation with the integral level-six action. -/
theorem LevelSixDeterminantMatrix.realMatrix_smul_smul {n : ℕ} (hn : 0 < n)
    (M : LevelSixDeterminantMatrix n) (g : CongruenceSubgroup.Gamma0 6) (z : ℍ) :
    (g • M).realMatrix hn • z = (g : SL(2, ℤ)) • (M.realMatrix hn • z) := by
  let G : GL (Fin 2) ℝ := Matrix.SpecialLinearGroup.mapGL ℝ g.val
  change (g • M).realMatrix hn • z = G • (M.realMatrix hn • z)
  rw [← mul_smul]
  congr 1
  apply Units.ext
  change (Int.castRingHom ℝ).mapMatrix (g • M).matrix =
    (Int.castRingHom ℝ).mapMatrix (g.val : Matrix (Fin 2) (Fin 2) ℤ) *
      (Int.castRingHom ℝ).mapMatrix M.matrix
  rw [M.smul_matrix, map_mul]

/-- Passing from an elliptic matrix to the ambient determinant correspondence
retains its original entries and level condition. -/
def LevelSixEllipticMatrix.toDeterminantMatrix {n : ℕ} {r : ℤ} {β : ZMod 12}
    (M : LevelSixEllipticMatrix n r β) : LevelSixDeterminantMatrix n :=
  ⟨M.matrix, M.determinant, M.level⟩

/-- Passing to the ambient determinant correspondence does not change
the actual fractional linear action of an elliptic matrix. -/
theorem LevelSixEllipticMatrix.toDeterminantMatrix_realMatrix {n : ℕ} {r : ℤ} {β : ZMod 12}
    (hn : 0 < n) (M : LevelSixEllipticMatrix n r β) :
    M.toDeterminantMatrix.realMatrix hn = M.realMatrix hn := by
  apply Units.ext
  rfl

end NewmanParity
