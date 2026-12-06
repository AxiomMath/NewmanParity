module

public import NewmanParity.LevelSixDiagonalInvariance
import NewmanParity.IntegerScaleCusps
import all NewmanParity.LevelSixDeterminantCosets
import all NewmanParity.LevelSixHauptmodulCusps
import all NewmanParity.EtaCusps
import Mathlib.Tactic.Ring

/-!
# Actual cusp coordinates of determinant representatives

Integral Hermite reduction writes every positive determinant matrix as
an ordinary integral modular matrix times a triangular matrix. The
four actual level-six cusp coordinates then give an exact affine
parameter for each factor at infinity. This keeps the width `w` and
the translation `j`, which affect fractional powers and their phases.
-/

public section

open Matrix UpperHalfPlane ModularGroup
open scoped MatrixGroups

namespace NewmanParity

/-- Every positive determinant representative admits an integral triangular
reduction, including when the determinant is divisible by two or three. -/
theorem LevelSixDeterminantMatrix.exists_triangular_reduction {n : ℕ} (hn : 0 < n)
    (A : LevelSixDeterminantMatrix n) :
    ∃ (g : SL(2, ℤ)) (a b d : ℤ), 0 < a ∧ 0 < d ∧ 0 ≤ b ∧ b < d ∧ a * d = n ∧
      A.matrix = (g : Matrix (Fin 2) (Fin 2) ℤ) * !![a, b; 0, d] := by
  exact fixedDetMatrix_factor_Hermite (n := (n : ℤ)) (by exact_mod_cast hn)
    ⟨A.matrix, A.determinant⟩

private theorem LevelSixDeterminantMatrix.analytic_cusp_coordinate_of_factorization
    {n w : ℕ} {a b d j : ℤ} {g : SL(2, ℤ)} (hn : 0 < n) (A : LevelSixDeterminantMatrix n)
    (ha : 0 < a) (hd : 0 < d) (hw : 0 < w)
    (hmat : A.matrix = (g : Matrix (Fin 2) (Fin 2) ℤ) * !![a, b; 0, d])
    (hJg : ∀ τ : ℍ, levelSixAnalyticJ (g • τ) =
      levelSixAnalyticJ (inverseCuspWidth w hw • (T ^ j • τ))) (z : ℍ) :
    levelSixAnalyticJ (A.realMatrix hn • z) =
      levelSixAnalyticJ (ofComplex (((a : ℂ) * (z : ℂ) + (b : ℂ) + (d : ℂ) * j) /
        ((d : ℂ) * w))) := by
  let U : GL (Fin 2) ℝ := Matrix.GeneralLinearGroup.mkOfDetNeZero
    !![(a : ℝ), (b : ℝ); 0, (d : ℝ)] (by
      rw [Matrix.det_fin_two_of, mul_zero, sub_zero]
      exact (mul_pos (by exact_mod_cast ha) (by exact_mod_cast hd)).ne')
  have hU : 0 < U.det.val := by
    change 0 < Matrix.det !![(a : ℝ), (b : ℝ); 0, (d : ℝ)]
    rw [Matrix.det_fin_two_of, mul_zero, sub_zero]
    exact mul_pos (by exact_mod_cast ha) (by exact_mod_cast hd)
  have hAg : A.realMatrix hn = Matrix.SpecialLinearGroup.mapGL ℝ g * U := by
    apply Units.ext
    change (Int.castRingHom ℝ).mapMatrix A.matrix =
      (Int.castRingHom ℝ).mapMatrix (g : Matrix (Fin 2) (Fin 2) ℤ) *
        !![(a : ℝ), (b : ℝ); 0, (d : ℝ)]
    rw [hmat, map_mul]
    congr 1
    ext i k
    fin_cases i <;> fin_cases k
    · rfl
    · rfl
    · change ((0 : ℤ) : ℝ) = 0
      exact Int.cast_zero
    · rfl
  have hUco (z : ℍ) : (U • z : ℍ) = ((a : ℂ) * (z : ℂ) + (b : ℂ)) / (d : ℂ) := by
    rw [coe_smul_of_det_pos hU]
    simp [UpperHalfPlane.num, UpperHalfPlane.denom, U]
  have hz : A.realMatrix hn • z = g • U • z := by rw [hAg, mul_smul]; rfl
  rw [hz, hJg]
  let V : ℍ := inverseCuspWidth w hw • (T ^ j • (U • z))
  have hV : (V : ℂ) = ((a : ℂ) * (z : ℂ) + (b : ℂ) + (d : ℂ) * j) /
      ((d : ℂ) * w) := by
    simp only [V, coe_pos_real_smul, inverseCuspWidth, Complex.real_smul, Complex.ofReal_inv,
      Complex.ofReal_natCast, modular_T_zpow_smul, coe_vadd, Complex.ofReal_intCast, hUco]
    have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    have hwC : (w : ℂ) ≠ 0 := by exact_mod_cast hw.ne'
    field_simp [hdC, hwC]
    ring
  rw [← hV, ofComplex_apply]

/-- At any determinant representative the analytic Hauptmodul is exactly
its value at an affine upper-half-plane parameter whose slope is `a/(dw)`.
The translation records both the triangular and cusp shifts. -/
theorem LevelSixDeterminantMatrix.exists_analytic_cusp_coordinate {n : ℕ} (hn : 0 < n)
    (A : LevelSixDeterminantMatrix n) :
    ∃ (a b d : ℤ) (w : ℕ) (j : ℤ),
      0 < a ∧ 0 < d ∧ 0 ≤ b ∧ b < d ∧ a * d = n ∧ 0 < w ∧ w ∣ 6 ∧
      ∀ z : ℍ, levelSixAnalyticJ (A.realMatrix hn • z) =
        levelSixAnalyticJ (ofComplex (((a : ℂ) * (z : ℂ) + (b : ℂ) + (d : ℂ) * j) /
          ((d : ℂ) * w))) := by
  obtain ⟨g, a, b, d, ha, hd, hb, hbd, hdet, hmat⟩ := A.exists_triangular_reduction hn
  obtain ⟨γ, i, j, hγ, hg⟩ := cusp_decomposition g
  obtain ⟨w, hw, hw₆, hi⟩ := levelSixAnalyticJ_cuspRepresentative i
  refine ⟨a, b, d, w, j, ha, hd, hb, hbd, hdet, hw, hw₆,
    A.analytic_cusp_coordinate_of_factorization hn ha hd hw hmat (fun τ ↦ ?_)⟩
  rw [hg, mul_smul, mul_smul, levelSixAnalyticJ_smul γ hγ, hi]

end NewmanParity
