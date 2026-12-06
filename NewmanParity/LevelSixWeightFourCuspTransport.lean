module

public import NewmanParity.LevelSixWeightFourQuotient
public import NewmanParity.LevelSixCuspBlockExpansion
import all NewmanParity.LevelSixWeightFourQuotient
import all NewmanParity.LevelSixWeightFourDifferential
import all NewmanParity.LevelSixDiagonalCuspBlocks
import all NewmanParity.LevelSixHauptmodulCusps
import all NewmanParity.LevelSixCuspIndex
import all NewmanParity.LevelSixCuspRepresentatives
import all NewmanParity.EtaCusps
import Mathlib.Tactic.FieldSimp

/-!
# Exact affine cusp transport of the weight-four eta form

The same four cusp representatives as for the Hauptmodul give the positive
weight-four factor `(a/D)^2`. Here `D` is the ordinary Hermite denominator
times the actual cusp width. The affine point retains the exact phase shift.
-/

public section

open Complex Matrix UpperHalfPlane ModularGroup
open scoped MatrixGroups

namespace NewmanParity

private theorem cuspRepresentative_exists_projective (i : Fin 4) :
    ∃ g : levelSixProjectiveGroup, ∀ z : ℍ, cuspRepresentative i • z =
      g.val (inverseCuspWidth (levelSixCuspWidth i) (levelSixCuspWidth_pos i) • z) := by
  let g₂ : levelSixProjectiveGroup := ⟨levelSixAtkinPerm false, levelSixAtkinPerm_mem false⟩
  let g₃ : levelSixProjectiveGroup := ⟨levelSixAtkinPerm true, levelSixAtkinPerm_mem true⟩
  let T₆ : CongruenceSubgroup.Gamma0 6 := gammaSixOfDvd T (by simp)
  let gT : levelSixProjectiveGroup := ⟨levelSixGammaPerm T₆, levelSixGammaPerm_mem T₆⟩
  fin_cases i
  · refine ⟨1, fun z ↦ ?_⟩
    change (1 : SL(2, ℤ)) • z = inverseCuspWidth 1 (by decide) • z
    apply UpperHalfPlane.ext
    simp [inverseCuspWidth, coe_pos_real_smul]
  · refine ⟨g₂ * (g₃ * gT), fun z ↦ ?_⟩
    change S • z = levelSixAtkinPerm false
      (levelSixAtkinPerm true (levelSixGammaPerm T₆ (inverseCuspWidth 6 (by decide) • z)))
    rw [cuspS_smul, levelSixFricke_eq_atkinLehner_comp, levelSixAtkinPerm_false_apply,
      levelSixAtkinPerm_true_apply, levelSixGammaPerm_apply]
    simp [T₆, gammaSixOfDvd, sixthScale, inverseCuspWidth, one_div]
  · refine ⟨g₂, fun z ↦ ?_⟩
    change cuspTwoMatrix • z = levelSixAtkinPerm false (inverseCuspWidth 2 (by decide) • z)
    rw [cuspTwoMatrix_smul, levelSixAtkinPerm_false_apply]
    simp [halfScale, inverseCuspWidth, one_div]
  · refine ⟨g₃, fun z ↦ ?_⟩
    change cuspThreeMatrix • z = levelSixAtkinPerm true (inverseCuspWidth 3 (by decide) • z)
    rw [cuspThreeMatrix_smul, levelSixAtkinPerm_true_apply]
    simp [thirdScale, inverseCuspWidth, one_div]

private noncomputable def triangularReal (a b d : ℕ) (ha : 0 < a) (hd : 0 < d) :
    GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![(a : ℝ), (b : ℝ); 0, (d : ℝ)] (by
    rw [Matrix.det_fin_two_of, mul_zero, sub_zero]
    exact (mul_pos (by exact_mod_cast ha) (by exact_mod_cast hd)).ne')

private theorem triangularReal_det (a b d : ℕ) (ha : 0 < a) (hd : 0 < d) :
    (triangularReal a b d ha hd).det.val = (a : ℝ) * d := by
  change Matrix.det !![(a : ℝ), (b : ℝ); 0, (d : ℝ)] = _
  rw [Matrix.det_fin_two_of, mul_zero, sub_zero]

private theorem triangularReal_det_pos (a b d : ℕ) (ha : 0 < a) (hd : 0 < d) :
    0 < (triangularReal a b d ha hd).det.val := by
  rw [triangularReal_det]
  exact mul_pos (by exact_mod_cast ha) (by exact_mod_cast hd)

private theorem triangularReal_denom (a b d : ℕ) (ha : 0 < a) (hd : 0 < d) (z : ℂ) :
    UpperHalfPlane.denom (triangularReal a b d ha hd) z = (d : ℂ) := by
  simp [UpperHalfPlane.denom, triangularReal]

private theorem triangularReal_smul_coe (a b d : ℕ) (ha : 0 < a) (hd : 0 < d) (z : ℍ) :
    (triangularReal a b d ha hd • z : ℍ).coe = ((a : ℂ) * z + (b : ℂ)) / d := by
  rw [coe_smul_of_det_pos (triangularReal_det_pos _ _ _ ha hd), triangularReal_denom]
  simp [UpperHalfPlane.num, triangularReal]

private theorem LevelSixDeterminantCuspData.representative_realMatrix_smul {n : ℕ}
    (hn : 0 < n) (x : LevelSixDeterminantCuspData n) (z : ℍ) :
    x.representative.realMatrix hn • z = x.cusp.matrix •
      (triangularReal x.a x.b x.d x.a_pos (Nat.zero_lt_of_lt x.b_lt_d) • z) := by
  let U := triangularReal x.a x.b x.d x.a_pos (Nat.zero_lt_of_lt x.b_lt_d)
  change x.representative.realMatrix hn • z = Matrix.SpecialLinearGroup.mapGL ℝ x.cusp.matrix •
    (U • z)
  rw [← mul_smul]
  congr 1
  apply Units.ext
  change (Int.castRingHom ℝ).mapMatrix
      ((x.cusp.matrix : Matrix (Fin 2) (Fin 2) ℤ) * !![(x.a : ℤ), x.b; 0, x.d]) =
    (Int.castRingHom ℝ).mapMatrix (x.cusp.matrix : Matrix (Fin 2) (Fin 2) ℤ) *
      !![(x.a : ℝ), x.b; 0, x.d]
  rw [map_mul]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private theorem LevelSixDeterminantCuspBlock.representative_exists_projective {n : ℕ}
    (hn : 0 < n) (B : LevelSixDeterminantCuspBlock n) (k : Fin B.den) :
    ∃ g : levelSixProjectiveGroup, ∀ z : ℍ,
      (B.toCuspData k).representative.realMatrix hn • z = g.val (B.point k z) := by
  obtain ⟨g, hg⟩ := cuspRepresentative_exists_projective B.i
  refine ⟨g, fun z ↦ ?_⟩
  let x := B.toCuspData k
  let U := triangularReal x.a x.b x.d x.a_pos (Nat.zero_lt_of_lt x.b_lt_d)
  let j : ℤ := ((k.val / B.d : ℕ) : ℤ)
  rw [x.representative_realMatrix_smul hn]
  change (cuspRepresentative B.i * T ^ j) • (U • z) = _
  rw [mul_smul, hg]
  congr 1
  apply UpperHalfPlane.ext
  rw [coe_pos_real_smul, modular_T_zpow_smul, coe_vadd, B.point_coe]
  simp only [inverseCuspWidth, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast,
    Complex.ofReal_intCast]
  rw [show ((U • z : ℍ) : ℂ) = ((x.a : ℂ) * z + (x.b : ℂ)) / x.d from
    triangularReal_smul_coe _ _ _ _ _ _]
  dsimp only [j]
  rw [Int.cast_natCast]
  have hden : (B.den : ℂ) = (B.d : ℂ) * (levelSixCuspWidth B.i : ℂ) := by
    rw [LevelSixDeterminantCuspBlock.den, Nat.cast_mul]
  have hb : (B.d : ℂ) ≠ 0 := by exact_mod_cast B.d_pos.ne'
  have hw : (levelSixCuspWidth B.i : ℂ) ≠ 0 := by
    exact_mod_cast (levelSixCuspWidth_pos B.i).ne'
  change (↑(levelSixCuspWidth B.i) : ℂ)⁻¹ *
      ((↑(k.val / B.d) : ℂ) + (((B.a : ℂ) * z + ↑(k.val % B.d)) / ↑B.d)) = _
  rw [hden, ← show (↑(k.val % B.d + B.d * (k.val / B.d)) : ℂ) = (k.val : ℂ) by
    rw [Nat.mod_add_div]]
  push_cast
  field_simp [hb, hw]
  ring

/-- The original determinant eta transport, written in the exact affine cusp
block coordinates. The factor is the square of the actual affine slope. -/
theorem LevelSixDeterminantCuspBlock.transportEta_eq {n : ℕ} (hn : 0 < n)
    (B : LevelSixDeterminantCuspBlock n) (k : Fin B.den) (z : ℍ) :
    levelSixDeterminantTransportEta hn
        ((levelSixDeterminantCuspBlockEquiv n).symm ⟨B, k⟩).coset z =
      ((B.a : ℂ) / B.den) ^ 2 * levelSixWeightFourEta (B.point k z) := by
  let x := B.toCuspData k
  let V := triangularReal B.a k.val B.den B.a_pos B.den_pos
  have hv (w : ℍ) : V • w = B.point k w := by
    apply UpperHalfPlane.ext
    exact (triangularReal_smul_coe _ _ _ B.a_pos B.den_pos w).trans (B.point_coe k w).symm
  obtain ⟨g, hg⟩ := B.representative_exists_projective hn k
  change levelSixDeterminantTransportEta hn x.coset z = _
  rw [LevelSixDeterminantCuspData.coset, levelSixDeterminantTransportEta_mk,
    levelSixWeightFourTransport_left_invariant (realMatrix_det_pos hn x.representative)
      (triangularReal_det_pos _ _ _ B.a_pos B.den_pos) g (fun w ↦ by rw [hv]; exact hg w),
    levelSixWeightFourTransport, hv, triangularReal_det, triangularReal_denom,
    Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_natCast]
  rw [mul_pow, div_pow]
  field_simp [show (B.den : ℂ) ≠ 0 by exact_mod_cast B.den_pos.ne']

end NewmanParity
