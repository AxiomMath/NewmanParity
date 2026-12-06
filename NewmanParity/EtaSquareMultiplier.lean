module

public import NewmanParity.EtaMultiplier
import all NewmanParity.EtaMultiplier

/-!
# The square of Dedekind eta and its integral multiplier

The weight-one character of `η²` factors through the residue characters at
four and three. The two finite residue identities are checked on the
matrices of determinant one, and the transformation follows from `S` and `T`.
-/

public section

open Complex UpperHalfPlane ModularForm ModularGroup
open scoped MatrixGroups ModularForm Real

namespace NewmanParity

private def etaQuarterExponent (a b c d : ZMod 4) : ZMod 4 :=
  if c.val % 2 = 1 then c * (a + d + 1) else a * (b - c + 1) - 1

private theorem etaQuarterExponent_S : ∀ a b c d : ZMod 4, a * d - b * c = 1 →
    etaQuarterExponent (-c) (-d) a b = etaQuarterExponent a b c d + 1 := by decide

private theorem etaQuarterExponent_T : ∀ a b c d : ZMod 4, a * d - b * c = 1 →
    etaQuarterExponent (a + c) (b + d) c d = etaQuarterExponent a b c d + 1 := by decide

private def etaQuarter (γ : SL(2, ℤ)) : ZMod 4 :=
  etaQuarterExponent (γ 0 0) (γ 0 1) (γ 1 0) (γ 1 1)

private theorem neg_I_pow_four : (-I : ℂ) ^ 4 = 1 := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, neg_sq, I_sq]
  norm_num

/-- The weight-one multiplier of the square of Dedekind eta on `SL(2,ℤ)`. -/
noncomputable def etaSquareMultiplier (γ : SL(2, ℤ)) : ℂ :=
  (-I) ^ (etaQuarter γ).val * (etaCubeRoot ^ 2) ^ (etaCube γ).val

private theorem etaSquareCubeRoot_pow_three : (etaCubeRoot ^ 2) ^ 3 = 1 := by
  rw [← pow_mul, Nat.mul_comm, pow_mul, etaCubeRoot_pow_three, one_pow]

private theorem etaSquareMultiplier_one : etaSquareMultiplier 1 = 1 := by
  have hq : etaQuarter 1 = 0 := by decide
  have hc : etaCube 1 = 0 := by decide
  simp only [etaSquareMultiplier, hq, hc, ZMod.val_zero, pow_zero, one_mul]

private theorem etaSquareMultiplier_mul_S (γ : SL(2, ℤ)) :
    etaSquareMultiplier (S * γ) = -I * etaSquareMultiplier γ := by
  have hs : etaQuarter (S * γ) = etaQuarter γ + 1 := by
    simpa [etaQuarter, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
      using etaQuarterExponent_S _ _ _ _ (det_residue 4 γ)
  have hc : etaCube (S * γ) = etaCube γ := by
    simpa [etaCube, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
      using etaCubeExponent_S _ _ _ _ (det_residue 3 γ)
  unfold etaSquareMultiplier
  rw [hs, hc, pow_val_add_of_pow_eq_one _ neg_I_pow_four]
  norm_num [show (1 : ZMod 4).val = 1 by decide, show (1 : ZMod 3).val = 1 by decide]
  ac_rfl

private theorem etaSquareMultiplier_mul_T (γ : SL(2, ℤ)) :
    etaSquareMultiplier (T * γ) = (-I * etaCubeRoot ^ 2) * etaSquareMultiplier γ := by
  have hs : etaQuarter (T * γ) = etaQuarter γ + 1 := by
    simpa [etaQuarter, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
      using etaQuarterExponent_T _ _ _ _ (det_residue 4 γ)
  have hc : etaCube (T * γ) = etaCube γ + 1 := by
    simpa [etaCube, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
      using etaCubeExponent_T _ _ _ _ (det_residue 3 γ)
  unfold etaSquareMultiplier
  rw [hs, hc, pow_val_add_of_pow_eq_one _ neg_I_pow_four,
    pow_val_add_of_pow_eq_one _ etaSquareCubeRoot_pow_three]
  norm_num [show (1 : ZMod 4).val = 1 by decide, show (1 : ZMod 3).val = 1 by decide]
  ac_rfl

private noncomputable def etaSquare (z : ℍ) : ℂ := η z ^ 2

private theorem csqrt_pow_two {z : ℂ} (hz : z ≠ 0) : sqrt z ^ 2 = z := by
  rw [sqrt_eq_exp hz, ← exp_natCast_mul,
    show ((2 : ℕ) : ℂ) * (log z / 2) = log z by push_cast; ring, exp_log hz]

private theorem etaSquare_slash_S : etaSquare ∣[(1 : ℤ)] S = (-I : ℂ) • etaSquare := by
  funext z
  have he : η (-(z : ℂ)⁻¹) = (sqrt I)⁻¹ * (sqrt z * η z) := by
    simpa [neg_div] using eta_comp_eq_csqrt_I_inv z.coe_im_pos
  rw [SL_slash_apply, ModularGroup.denom_S, UpperHalfPlane.modular_S_smul]
  simp only [etaSquare, inv_neg, he, mul_pow, inv_pow, csqrt_pow_two I_ne_zero,
    csqrt_pow_two z.ne_zero, inv_I, zpow_neg, zpow_one, Pi.smul_apply, smul_eq_mul]
  field_simp [z.ne_zero]

private theorem etaSquare_slash_T :
    etaSquare ∣[(1 : ℤ)] T = (-I * etaCubeRoot ^ 2) • etaSquare := by
  have hroot : exp (2 * π * I / 24) ^ 2 = -I * etaCubeRoot ^ 2 := by
    have hi : (-I : ℂ) = exp (-(π / 2 * I)) := by
      rw [exp_neg, exp_pi_div_two_mul_I, inv_I]
    rw [← exp_natCast_mul, etaCubeRoot, ← exp_natCast_mul, hi, ← exp_add,
      show -(↑π / 2 * I) + ((2 : ℕ) : ℂ) * (-(2 * π * I) / 3) =
        ((2 : ℕ) : ℂ) * (2 * π * I / 24) + -(2 * π * I) by push_cast; ring,
      exp_add, exp_neg, exp_two_pi_mul_I, inv_one, mul_one]
  funext z
  rw [SL_slash_apply, UpperHalfPlane.modular_T_smul]
  have hd : denom T z = 1 := by simp [ModularGroup.denom_apply]
  simp [hd, etaSquare, UpperHalfPlane.coe_vadd, add_comm (1 : ℂ), eta_translate_one, mul_pow, hroot]

private theorem etaSquare_slash (γ : SL(2, ℤ)) :
    etaSquare ∣[(1 : ℤ)] γ = etaSquareMultiplier γ • etaSquare := by
  induction γ using (FixedDetMatrices.induction_on one_ne_zero) with
  | h0 A ha hc _ hd =>
    rw [FixedDetMatrices.reps_one_id A ha hc hd, SlashAction.slash_one,
      etaSquareMultiplier_one, one_smul]
  | hS B hb =>
    let γ : SL(2, ℤ) := B
    change etaSquare ∣[(1 : ℤ)] γ = etaSquareMultiplier γ • etaSquare at hb
    change etaSquare ∣[(1 : ℤ)] (S * γ) = etaSquareMultiplier (S * γ) • etaSquare
    rw [SlashAction.slash_mul, etaSquare_slash_S, SL_smul_slash, hb,
      etaSquareMultiplier_mul_S, smul_smul]
  | hT B hb =>
    let γ : SL(2, ℤ) := B
    change etaSquare ∣[(1 : ℤ)] γ = etaSquareMultiplier γ • etaSquare at hb
    change etaSquare ∣[(1 : ℤ)] (T * γ) = etaSquareMultiplier (T * γ) • etaSquare
    rw [SlashAction.slash_mul, etaSquare_slash_T, SL_smul_slash, hb,
      etaSquareMultiplier_mul_T, smul_smul]

/-- The integral determinant-one transformation of the square of Dedekind eta. -/
theorem eta_square_transform (γ : SL(2, ℤ)) (z : ℍ) :
    η (γ • z : ℍ) ^ 2 = etaSquareMultiplier γ * denom γ z * η z ^ 2 := by
  have h := congrFun (etaSquare_slash γ) z
  rw [SL_slash_apply] at h
  simp only [etaSquare, Pi.smul_apply, smul_eq_mul, zpow_neg, zpow_one] at h
  calc
    _ = (etaSquareMultiplier γ * η z ^ 2) * denom γ z :=
      (mul_inv_eq_iff_eq_mul₀ (denom_ne_zero γ z)).mp h
    _ = _ := by ac_rfl

end NewmanParity
