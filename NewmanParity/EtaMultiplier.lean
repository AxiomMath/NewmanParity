module

public import NewmanParity.EtaAnalytic
public import Mathlib.NumberTheory.ModularForms.Discriminant
public import Mathlib.NumberTheory.ModularForms.DedekindEta
import Mathlib.Analysis.Complex.Periodic
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# The fourth-power eta multiplier

We use the transformation of Dedekind eta under inversion and its product formula under
translation. The resulting weight-two multiplier is determined by residues modulo two and three.
The character at two is the sign of the permutation of the nonzero vectors; the character at
three is determined by the three cosets of the quaternion subgroup in `SL(2, ZMod 3)`.
-/

public section

open Complex UpperHalfPlane ModularForm ModularGroup SlashInvariantForm
open scoped MatrixGroups ModularForm Real

namespace NewmanParity

/-- The sign exponent of the permutation of the three nonzero vectors over `ZMod 2`. -/
@[expose] def etaSignExponent (a b c d : ZMod 2) : ZMod 2 :=
  if a + d = 0 ∧ ¬(a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 1) then 1 else 0

private def quaternionResidue (a b c d : ZMod 3) : Prop :=
  a + d = 0 ∨ (b = 0 ∧ c = 0 ∧ a = d)

private instance (a b c d : ZMod 3) : Decidable (quaternionResidue a b c d) := by
  unfold quaternionResidue
  infer_instance

private def etaCubeExponent (a b c d : ZMod 3) : ZMod 3 :=
  if quaternionResidue a b c d then 0
  else if quaternionResidue (a - c) (b - d) c d then 1 else 2

/-- Left multiplication by the inversion matrix reverses the sign. -/
theorem etaSignExponent_S : ∀ a b c d : ZMod 2, a * d - b * c = 1 →
    etaSignExponent (-c) (-d) a b = etaSignExponent a b c d + 1 := by decide

/-- Left multiplication by the translation matrix reverses the sign. -/
theorem etaSignExponent_T : ∀ a b c d : ZMod 2, a * d - b * c = 1 →
    etaSignExponent (a + c) (b + d) c d = etaSignExponent a b c d + 1 := by decide

private theorem etaCubeExponent_S : ∀ a b c d : ZMod 3, a * d - b * c = 1 →
    etaCubeExponent (-c) (-d) a b = etaCubeExponent a b c d := by decide

private theorem etaCubeExponent_T : ∀ a b c d : ZMod 3, a * d - b * c = 1 →
    etaCubeExponent (a + c) (b + d) c d = etaCubeExponent a b c d + 1 := by decide

private theorem etaCubeExponent_conj : ∀ a b c d : ZMod 3, a * d - b * c = 1 →
    etaCubeExponent a (2 * b) (2 * c) d = -etaCubeExponent a b c d := by decide

private noncomputable def etaCubeRoot : ℂ := exp (-(2 * π * I) / 3)

private theorem etaCubeRoot_pow_three : etaCubeRoot ^ 3 = 1 := by
  rw [etaCubeRoot, ← exp_natCast_mul,
    show ((3 : ℕ) : ℂ) * (-(2 * π * I) / 3) = -(2 * π * I) by push_cast; ring,
    exp_neg, exp_two_pi_mul_I, inv_one]

private theorem pow_val_add_of_pow_eq_one {n : ℕ} [NeZero n] (x : ℂ)
    (hx : x ^ n = 1) (a b : ZMod n) : x ^ (a + b).val = x ^ a.val * x ^ b.val := by
  rw [ZMod.val_add, ← pow_add]
  have h := congrArg (fun k : ℕ ↦ x ^ k) (Nat.mod_add_div (a.val + b.val) n)
  rwa [pow_add, pow_mul, hx, one_pow, mul_one] at h

private def etaSign (γ : SL(2, ℤ)) : ZMod 2 :=
  etaSignExponent (γ 0 0) (γ 0 1) (γ 1 0) (γ 1 1)

private def etaCube (γ : SL(2, ℤ)) : ZMod 3 :=
  etaCubeExponent (γ 0 0) (γ 0 1) (γ 1 0) (γ 1 1)

/-- The weight-two multiplier of the fourth power of Dedekind eta on `SL(2, ℤ)`. -/
noncomputable def etaFourthMultiplier (γ : SL(2, ℤ)) : ℂ :=
  (-1) ^ (etaSign γ).val * etaCubeRoot ^ (etaCube γ).val

/-- Inversion multiplies the fourth power of eta, in weight two, by `−1`. -/
@[simp] theorem etaFourthMultiplier_S : etaFourthMultiplier S = -1 := by
  rw [etaFourthMultiplier, show etaSign S = 1 by decide, show etaCube S = 0 by decide]
  simp [show (1 : ZMod 2).val = 1 by decide]

private theorem det_residue (n : ℕ) (γ : SL(2, ℤ)) :
    (γ 0 0 : ZMod n) * (γ 1 1 : ZMod n) - (γ 0 1 : ZMod n) * (γ 1 0 : ZMod n) = 1 := by
  have h : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using γ.det_coe
  simpa using congrArg (Int.castRingHom (ZMod n)) h

/-- The eta fourth-power multiplier is trivial when both off-diagonal
entries are divisible by six. The diagonal residues are then scalar at
both 2 and 3 by determinant one. -/
theorem etaFourthMultiplier_eq_one_of_six_dvd (γ : SL(2, ℤ))
    (hb : (6 : ℤ) ∣ γ 0 1) (hc : (6 : ℤ) ∣ γ 1 0) : etaFourthMultiplier γ = 1 := by
  have hzero {n : ℕ} (hn : (n : ℤ) ∣ 6) (x : ℤ) (hx : (6 : ℤ) ∣ x) :
      (x : ZMod n) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd x n).mpr (hn.trans hx)
  have hb₂ := hzero (n := 2) (by decide) _ hb
  have hc₂ := hzero (n := 2) (by decide) _ hc
  have hb₃ := hzero (n := 3) (by decide) _ hb
  have hc₃ := hzero (n := 3) (by decide) _ hc
  have hd₂ := det_residue 2 γ
  have hd₃ := det_residue 3 γ
  simp only [hb₂, hc₂, mul_zero, sub_zero] at hd₂
  simp only [hb₃, hc₃, mul_zero, sub_zero] at hd₃
  have h₂ : ∀ a d : ZMod 2, a * d = 1 → etaSignExponent a 0 0 d = 0 := by decide
  have h₃ : ∀ a d : ZMod 3, a * d = 1 → etaCubeExponent a 0 0 d = 0 := by decide
  have hs : etaSign γ = 0 := by simpa only [etaSign, hb₂, hc₂] using h₂ _ _ hd₂
  have ht : etaCube γ = 0 := by simpa only [etaCube, hb₃, hc₃] using h₃ _ _ hd₃
  simp only [etaFourthMultiplier, hs, ht, ZMod.val_zero, pow_zero, one_mul]

/-- The fourth-power eta multiplier always has absolute value one. -/
theorem norm_etaFourthMultiplier (γ : SL(2, ℤ)) : ‖etaFourthMultiplier γ‖ = 1 := by
  have h : ‖etaCubeRoot‖ = 1 := by
    rw [etaCubeRoot, norm_exp]
    simp [div_ofNat_re, mul_re]
  simp [etaFourthMultiplier, h]

private theorem etaFourthMultiplier_one : etaFourthMultiplier 1 = 1 := by
  have hs : etaSign 1 = 0 := by decide
  have hc : etaCube 1 = 0 := by decide
  rw [etaFourthMultiplier, hs, hc, ZMod.val_zero, ZMod.val_zero, pow_zero, pow_zero, one_mul]

private theorem etaFourthMultiplier_mul_S (γ : SL(2, ℤ)) :
    etaFourthMultiplier (S * γ) = -etaFourthMultiplier γ := by
  have hs : etaSign (S * γ) = etaSign γ + 1 := by
    simpa [etaSign, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
      using etaSignExponent_S _ _ _ _ (det_residue 2 γ)
  have hc : etaCube (S * γ) = etaCube γ := by
    simpa [etaCube, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
      using etaCubeExponent_S _ _ _ _ (det_residue 3 γ)
  unfold etaFourthMultiplier
  rw [hs, hc,
    pow_val_add_of_pow_eq_one _ (by norm_num : (-1 : ℂ) ^ 2 = 1)]
  simp only [ZMod.val_one, pow_one, mul_neg, mul_one, neg_mul]

private theorem etaFourthMultiplier_mul_T (γ : SL(2, ℤ)) :
    etaFourthMultiplier (T * γ) = (-etaCubeRoot) * etaFourthMultiplier γ := by
  have hs : etaSign (T * γ) = etaSign γ + 1 := by
    simpa [etaSign, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
      using etaSignExponent_T _ _ _ _ (det_residue 2 γ)
  have hc : etaCube (T * γ) = etaCube γ + 1 := by
    simpa [etaCube, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
      using etaCubeExponent_T _ _ _ _ (det_residue 3 γ)
  unfold etaFourthMultiplier
  rw [hs, hc,
    pow_val_add_of_pow_eq_one _ (by norm_num : (-1 : ℂ) ^ 2 = 1),
    pow_val_add_of_pow_eq_one _ etaCubeRoot_pow_three]
  simp only [ZMod.val_one, pow_one, mul_neg, neg_mul]
  ring

private noncomputable def etaFourth (z : ℍ) : ℂ := η z ^ 4

private theorem csqrt_pow_four {z : ℂ} (hz : z ≠ 0) : sqrt z ^ 4 = z ^ 2 := by
  rw [sqrt_eq_exp hz, ← exp_natCast_mul,
    show ((4 : ℕ) : ℂ) * (log z / 2) = (2 : ℕ) * log z by push_cast; ring,
    exp_natCast_mul, exp_log hz]

private theorem etaFourth_slash_S : etaFourth ∣[(2 : ℤ)] S = (-1 : ℂ) • etaFourth := by
  funext z
  have he : η (-(z : ℂ)⁻¹) = (sqrt I)⁻¹ * (sqrt z * η z) := by
    simpa [neg_div] using eta_comp_eq_csqrt_I_inv z.coe_im_pos
  rw [SL_slash_apply, ModularGroup.denom_S, UpperHalfPlane.modular_S_smul]
  simp only [etaFourth, inv_neg, he, mul_pow, inv_pow,
    csqrt_pow_four I_ne_zero, csqrt_pow_four z.ne_zero, I_sq, inv_neg, inv_one, zpow_neg,
    zpow_ofNat, Pi.smul_apply, smul_eq_mul]
  field_simp [z.ne_zero]

/-- Translation by one multiplies Dedekind eta by its twenty-fourth root of unity. -/
theorem eta_translate_one (z : ℂ) :
    η (z + 1) = exp (2 * π * I / 24) * η z := by
  have hq1 : Function.Periodic.qParam 1 (z + 1) = Function.Periodic.qParam 1 z := by
    unfold Function.Periodic.qParam
    push_cast
    rw [show 2 * π * I * (z + 1) / (1 : ℂ) = 2 * π * I * z / (1 : ℂ) + 2 * π * I by ring,
      exp_add, exp_two_pi_mul_I, mul_one]
  have hq24 : Function.Periodic.qParam 24 (z + 1) =
      exp (2 * π * I / 24) * Function.Periodic.qParam 24 z := by
    unfold Function.Periodic.qParam
    push_cast
    rw [show 2 * π * I * (z + 1) / (24 : ℂ) = 2 * π * I / 24 + 2 * π * I * z / 24 by ring,
      exp_add]
  simp only [ModularForm.eta, hq24, eta_q, hq1, mul_assoc]

private theorem etaFourth_slash_T : etaFourth ∣[(2 : ℤ)] T = (-etaCubeRoot) • etaFourth := by
  have hroot : exp (2 * π * I / 24) ^ 4 = -etaCubeRoot := by
    rw [← exp_natCast_mul, etaCubeRoot,
      show ((4 : ℕ) : ℂ) * (2 * π * I / 24) = π * I + -(2 * π * I) / 3 by push_cast; ring,
      exp_add, exp_pi_mul_I, neg_one_mul]
  funext z
  rw [SL_slash_apply, UpperHalfPlane.modular_T_smul]
  have hd : denom T z = 1 := by simp [ModularGroup.denom_apply]
  simp [hd, etaFourth, UpperHalfPlane.coe_vadd, add_comm (1 : ℂ), eta_translate_one, mul_pow, hroot]

private theorem etaFourth_slash (γ : SL(2, ℤ)) :
    etaFourth ∣[(2 : ℤ)] γ = etaFourthMultiplier γ • etaFourth := by
  induction γ using (FixedDetMatrices.induction_on one_ne_zero) with
  | h0 A ha hc _ hd =>
    rw [FixedDetMatrices.reps_one_id A ha hc hd, SlashAction.slash_one,
      etaFourthMultiplier_one, one_smul]
  | hS B hb =>
    let γ : SL(2, ℤ) := B
    change etaFourth ∣[(2 : ℤ)] γ = etaFourthMultiplier γ • etaFourth at hb
    change etaFourth ∣[(2 : ℤ)] (S * γ) = etaFourthMultiplier (S * γ) • etaFourth
    rw [SlashAction.slash_mul, etaFourth_slash_S, SL_smul_slash, hb,
      etaFourthMultiplier_mul_S, smul_smul, neg_one_mul]
  | hT B hb =>
    let γ : SL(2, ℤ) := B
    change etaFourth ∣[(2 : ℤ)] γ = etaFourthMultiplier γ • etaFourth at hb
    change etaFourth ∣[(2 : ℤ)] (T * γ) = etaFourthMultiplier (T * γ) • etaFourth
    rw [SlashAction.slash_mul, etaFourth_slash_T, SL_smul_slash, hb,
      etaFourthMultiplier_mul_T, smul_smul]

/-- The integral determinant-one transformation of the fourth power of Dedekind eta. -/
theorem eta_fourth_transform (γ : SL(2, ℤ)) (z : ℍ) :
    η (γ • z : ℍ) ^ 4 = etaFourthMultiplier γ * denom γ z ^ (2 : ℕ) * η z ^ 4 := by
  have h := congrFun (etaFourth_slash γ) z
  rw [SL_slash_apply] at h
  simp only [etaFourth, Pi.smul_apply, smul_eq_mul, zpow_neg, zpow_ofNat] at h
  calc
    _ = (etaFourthMultiplier γ * η z ^ 4) * denom γ z ^ (2 : ℕ) :=
      (mul_inv_eq_iff_eq_mul₀ (pow_ne_zero _ (denom_ne_zero γ z))).mp h
    _ = _ := by ac_rfl

private theorem pow_pow_comm (x : ℂ) (m n : ℕ) : (x ^ m) ^ n = (x ^ n) ^ m := by
  rw [← pow_mul, ← pow_mul, Nat.mul_comm]

private theorem etaFourthMultiplier_pow_three (γ : SL(2, ℤ)) :
    etaFourthMultiplier γ ^ 3 = (-1 : ℂ) ^ (etaSign γ).val := by
  rw [etaFourthMultiplier, mul_pow, pow_pow_comm (-1 : ℂ), pow_pow_comm etaCubeRoot,
    etaCubeRoot_pow_three, one_pow, mul_one]
  norm_num

private theorem eta_twelfth_transform (γ : SL(2, ℤ)) (z : ℍ) :
    η (γ • z : ℍ) ^ 12 = (-1 : ℂ) ^ (etaSign γ).val * denom γ z ^ (6 : ℕ) * η z ^ 12 := by
  have h := congrArg (fun x : ℂ ↦ x ^ (3 : ℕ)) (eta_fourth_transform γ z)
  simpa only [mul_pow, etaFourthMultiplier_pow_three, ← pow_mul] using h

/-- Multiply a point of the upper half-plane by a positive integer. -/
@[expose] def scalePoint (n : ℕ) (hn : 0 < n) (z : ℍ) : ℍ :=
  ⟨(n : ℂ) * z, by
    have hr : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    simpa [Complex.mul_im] using mul_pos hr z.coe_im_pos⟩

@[simp] theorem coe_scalePoint (n : ℕ) (hn : 0 < n) (z : ℍ) :
    (scalePoint n hn z : ℂ) = (n : ℂ) * z := rfl

/-- Conjugate an integral matrix with lower-left entry divisible by `n` by `diag(n, 1)`. -/
@[expose] def rescaledMatrix (γ : SL(2, ℤ)) (n : ℕ) (k : ℤ)
    (hk : (n : ℤ) * k = γ 1 0) : SL(2, ℤ) :=
  Matrix.SpecialLinearGroup.mk !![γ 0 0, (n : ℤ) * γ 0 1; k, γ 1 1] (by
    rw [Matrix.det_fin_two_of]
    calc
      _ = γ 0 0 * γ 1 1 - γ 0 1 * ((n : ℤ) * k) := by ring
      _ = 1 := by rw [hk]; simpa only [Matrix.det_fin_two] using γ.det_coe)

private theorem rescaledMatrix_one (γ : SL(2, ℤ)) :
    rescaledMatrix γ 1 (γ 1 0) (by simp) = γ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rescaledMatrix]

/-- Conjugation by positive integer scaling preserves the denominator factor. -/
theorem rescaledMatrix_denom (γ : SL(2, ℤ)) (n : ℕ) (hn : 0 < n) (k : ℤ)
    (hk : (n : ℤ) * k = γ 1 0) (z : ℍ) :
    denom (rescaledMatrix γ n k hk) (scalePoint n hn z) = denom γ z := by
  have hc : (n : ℂ) * (k : ℂ) = (γ 1 0 : ℂ) := by exact_mod_cast hk
  simp only [ModularGroup.denom_apply, coe_scalePoint]
  change (k : ℂ) * ((n : ℂ) * z) + (γ 1 1 : ℂ) = _
  rw [← mul_assoc, mul_comm (k : ℂ), hc]

/-- The conjugated matrix acts equivariantly on the scaled upper half-plane. -/
theorem rescaledMatrix_smul (γ : SL(2, ℤ)) (n : ℕ) (hn : 0 < n) (k : ℤ)
    (hk : (n : ℤ) * k = γ 1 0) (z : ℍ) :
    rescaledMatrix γ n k hk • scalePoint n hn z = scalePoint n hn (γ • z) := by
  have hc : (n : ℂ) * (k : ℂ) = (γ 1 0 : ℂ) := by exact_mod_cast hk
  apply UpperHalfPlane.ext
  rw [coe_specialLinearGroup_apply, coe_scalePoint, coe_scalePoint,
    coe_specialLinearGroup_apply]
  change ((γ 0 0 : ℂ) * ((n : ℂ) * z) + (((n : ℤ) * γ 0 1 : ℤ) : ℂ)) /
      ((k : ℂ) * ((n : ℂ) * z) + (γ 1 1 : ℂ)) =
    (n : ℂ) * (((γ 0 0 : ℂ) * z + (γ 0 1 : ℂ)) / ((γ 1 0 : ℂ) * z + (γ 1 1 : ℂ)))
  push_cast
  rw [← mul_assoc (k : ℂ), mul_comm (k : ℂ), hc, ← mul_div_assoc]
  congr 1
  ring

private theorem etaSign_rescaledMatrix_eq (γ : SL(2, ℤ)) {m n : ℕ} {k l : ℤ}
    (hk : (m : ℤ) * k = γ 1 0) (hl : (n : ℤ) * l = γ 1 0)
    (hn : (m : ZMod 2) = n) (hc : (k : ZMod 2) = l) :
    etaSign (rescaledMatrix γ m k hk) = etaSign (rescaledMatrix γ n l hl) := by
  simp [etaSign, rescaledMatrix, hn, hc]

private theorem etaCube_rescaledMatrix_neg (γ : SL(2, ℤ)) {m n : ℕ} {k l : ℤ}
    (hk : (m : ℤ) * k = γ 1 0) (hl : (n : ℤ) * l = γ 1 0)
    (hn : (m : ZMod 3) = 2 * (n : ZMod 3)) (hc : (k : ZMod 3) = 2 * (l : ZMod 3)) :
    etaCube (rescaledMatrix γ m k hk) = -etaCube (rescaledMatrix γ n l hl) := by
  simpa [etaCube, rescaledMatrix, hn, hc, mul_assoc] using
    etaCubeExponent_conj _ _ _ _ (det_residue 3 (rescaledMatrix γ n l hl))

private theorem etaFourthMultiplier_mul_of_etaCube_neg {γ δ : SL(2, ℤ)}
    (hc : etaCube δ = -etaCube γ) :
    etaFourthMultiplier γ * etaFourthMultiplier δ =
      (-1 : ℂ) ^ (etaSign γ).val * (-1 : ℂ) ^ (etaSign δ).val := by
  unfold etaFourthMultiplier
  rw [mul_mul_mul_comm, hc, ← pow_val_add_of_pow_eq_one _ etaCubeRoot_pow_three,
    add_neg_cancel, ZMod.val_zero, pow_zero, mul_one]

private theorem eta_fourth_scaled_transform (γ : SL(2, ℤ)) (n : ℕ) (hn : 0 < n) (k : ℤ)
    (hk : (n : ℤ) * k = γ 1 0) (z : ℍ) :
    η ((n : ℂ) * (γ • z : ℍ)) ^ 4 =
      etaFourthMultiplier (rescaledMatrix γ n k hk) * denom γ z ^ (2 : ℕ) *
        η ((n : ℂ) * z) ^ 4 := by
  have h := eta_fourth_transform (rescaledMatrix γ n k hk) (scalePoint n hn z)
  rw [rescaledMatrix_denom] at h
  simpa only [rescaledMatrix_smul, coe_scalePoint] using h

private theorem etaFourthMultiplier_ne_zero (γ : SL(2, ℤ)) : etaFourthMultiplier γ ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (exp_ne_zero _))

/-- The actual level-three eta quotient is invariant under `Γ₀(3)`. -/
theorem levelThreeAnalyticT_smul (γ : SL(2, ℤ)) (hγ : (3 : ℤ) ∣ γ 1 0) (z : ℍ) :
    levelThreeAnalyticT (γ • z) = levelThreeAnalyticT z := by
  obtain ⟨k, hk⟩ := hγ
  have h3 : ((3 : ℕ) : ℤ) * k = γ 1 0 := hk.symm
  let γ₃ := rescaledMatrix γ 3 k h3
  have hs : etaSign γ₃ = etaSign γ := by
    conv_rhs => rw [← rescaledMatrix_one γ]
    refine etaSign_rescaledMatrix_eq γ h3 (by simp) (by decide) ?_
    rw [hk]
    push_cast
    simp [show (3 : ZMod 2) = 1 by decide]
  have hu := eta_twelfth_transform γ z
  have hv := eta_twelfth_transform γ₃ (scalePoint 3 (by decide) z)
  dsimp only [γ₃] at hv
  rw [rescaledMatrix_denom] at hv
  simp only [rescaledMatrix_smul, coe_scalePoint, Nat.cast_ofNat] at hv
  change etaSign (rescaledMatrix γ 3 k h3) = etaSign γ at hs
  rw [hs] at hv
  simp only [levelThreeAnalyticT, div_pow, hu, hv]
  exact mul_div_mul_left _ _
    (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (denom_ne_zero γ z)))

/-- The actual level-six eta quotient is invariant under `Γ₀(6)`. -/
theorem levelSixAnalyticU_smul (γ : SL(2, ℤ)) (hγ : (6 : ℤ) ∣ γ 1 0) (z : ℍ) :
    levelSixAnalyticU (γ • z) = levelSixAnalyticU z := by
  obtain ⟨k, hk⟩ := hγ
  have h2 : ((2 : ℕ) : ℤ) * (3 * k) = γ 1 0 := by rw [hk]; ring
  have h3 : ((3 : ℕ) : ℤ) * (2 * k) = γ 1 0 := by rw [hk]; ring
  have h6 : ((6 : ℕ) : ℤ) * k = γ 1 0 := hk.symm
  let γ₂ := rescaledMatrix γ 2 (3 * k) h2
  let γ₃ := rescaledMatrix γ 3 (2 * k) h3
  let γ₆ := rescaledMatrix γ 6 k h6
  have hs₃ : etaSign γ₃ = etaSign γ := by
    conv_rhs => rw [← rescaledMatrix_one γ]
    refine etaSign_rescaledMatrix_eq γ h3 (by simp) (by decide) ?_
    rw [hk]
    push_cast
    simp [show (2 : ZMod 2) = 0 by decide, show (6 : ZMod 2) = 0 by decide]
  have hs₆ : etaSign γ₆ = etaSign γ₂ := by
    refine etaSign_rescaledMatrix_eq γ h6 h2 (by decide) ?_
    push_cast
    simp [show (3 : ZMod 2) = 1 by decide]
  have hc₂ : etaCube γ₂ = -etaCube γ := by
    conv_rhs => rw [← rescaledMatrix_one γ]
    refine etaCube_rescaledMatrix_neg γ h2 (by simp) (by decide) ?_
    rw [hk]
    push_cast
    simp [show (3 : ZMod 3) = 0 by decide, show (6 : ZMod 3) = 0 by decide]
  have hc₆ : etaCube γ₆ = -etaCube γ₃ := by
    refine etaCube_rescaledMatrix_neg γ h6 h3 (by decide) ?_
    push_cast
    rw [← mul_assoc, show (2 : ZMod 3) * 2 = 1 by decide, one_mul]
  have hm : etaFourthMultiplier γ * etaFourthMultiplier γ₂ =
      etaFourthMultiplier γ₃ * etaFourthMultiplier γ₆ := by
    rw [etaFourthMultiplier_mul_of_etaCube_neg hc₂, etaFourthMultiplier_mul_of_etaCube_neg hc₆,
      hs₃, hs₆]
  have he₁ := eta_fourth_transform γ z
  have he₂ := eta_fourth_scaled_transform γ 2 (by decide) (3 * k) h2 z
  have he₃ := eta_fourth_scaled_transform γ 3 (by decide) (2 * k) h3 z
  have he₆ := eta_fourth_scaled_transform γ 6 (by decide) k h6 z
  simp only [Nat.cast_ofNat] at he₂ he₃ he₆
  let C := etaFourthMultiplier γ * etaFourthMultiplier γ₂ * (denom γ z ^ (2 : ℕ)) ^ 2
  have hC : C ≠ 0 :=
    mul_ne_zero (mul_ne_zero (etaFourthMultiplier_ne_zero γ) (etaFourthMultiplier_ne_zero γ₂))
      (pow_ne_zero _ (pow_ne_zero _ (denom_ne_zero γ z)))
  simp only [levelSixAnalyticU, div_pow, mul_pow, he₁, he₂, he₃, he₆]
  calc
    _ = (C * (η z ^ 4 * η (2 * (z : ℂ)) ^ 4)) /
        (C * (η (3 * (z : ℂ)) ^ 4 * η (6 * (z : ℂ)) ^ 4)) := by
      unfold C
      congr 1
      · simp only [pow_two, γ₂]
        ac_rfl
      · rw [hm]
        simp only [pow_two, γ₃, γ₆]
        ac_rfl
    _ = _ := mul_div_mul_left _ _ hC

/-- The level-six trace function is invariant under `Γ₀(6)`. -/
theorem levelSixAnalyticJ_smul (γ : SL(2, ℤ)) (hγ : (6 : ℤ) ∣ γ 1 0) (z : ℍ) :
    levelSixAnalyticJ (γ • z) = levelSixAnalyticJ z := by
  simp only [levelSixAnalyticJ, levelSixAnalyticU_smul γ hγ z]

private def etaSL2 (a b c d : ℤ) (h : a * d - b * c = 1) : SL(2, ℤ) :=
  Matrix.SpecialLinearGroup.mk !![a, b; c, d] (by simpa [Matrix.det_fin_two_of] using h)

private theorem coe_etaSL2_smul (a b c d : ℤ) (h : a * d - b * c = 1) (z : ℍ) :
    ((etaSL2 a b c d h • z : ℍ) : ℂ) =
      ((a : ℂ) * z + (b : ℂ)) / ((c : ℂ) * z + (d : ℂ)) := by
  rw [coe_specialLinearGroup_apply]
  rfl

private theorem denom_etaSL2 (a b c d : ℤ) (h : a * d - b * c = 1) (z : ℍ) :
    denom (etaSL2 a b c d h) z = (c : ℂ) * z + (d : ℂ) := rfl

private def atkinTwoMatrix (i : Fin 4) : SL(2, ℤ) :=
  ![etaSL2 1 (-1) 3 (-2) (by decide), etaSL2 2 (-1) 3 (-1) (by decide),
    etaSL2 1 (-3) 1 (-2) (by decide), etaSL2 2 (-3) 1 (-1) (by decide)] i

private def atkinThreeMatrix (i : Fin 4) : SL(2, ℤ) :=
  ![etaSL2 1 (-2) 2 (-3) (by decide), etaSL2 1 (-4) 1 (-3) (by decide),
    etaSL2 3 (-2) 2 (-1) (by decide), etaSL2 3 (-4) 1 (-1) (by decide)] i

/-- The level-six Atkin–Lehner map `z ↦ (2 z - 1) / (6 z - 2)`. -/
noncomputable def levelSixAtkinLehnerTwo (z : ℍ) : ℍ :=
  atkinTwoMatrix 0 • scalePoint 2 (by decide) z

/-- The level-six Atkin–Lehner map `z ↦ (3 z - 2) / (6 z - 3)`. -/
noncomputable def levelSixAtkinLehnerThree (z : ℍ) : ℍ :=
  atkinThreeMatrix 0 • scalePoint 3 (by decide) z

@[simp] theorem coe_levelSixAtkinLehnerTwo (z : ℍ) :
    (levelSixAtkinLehnerTwo z : ℂ) = (2 * (z : ℂ) - 1) / (6 * (z : ℂ) - 2) := by
  simp only [levelSixAtkinLehnerTwo, atkinTwoMatrix, Matrix.cons_val_zero, coe_etaSL2_smul,
    coe_scalePoint]
  push_cast
  ring

@[simp] theorem coe_levelSixAtkinLehnerThree (z : ℍ) :
    (levelSixAtkinLehnerThree z : ℂ) = (3 * (z : ℂ) - 2) / (6 * (z : ℂ) - 3) := by
  simp only [levelSixAtkinLehnerThree, atkinThreeMatrix, Matrix.cons_val_zero, coe_etaSL2_smul,
    coe_scalePoint]
  push_cast
  ring

private theorem atkinTwoDenom_ne_zero (z : ℍ) : 3 * (z : ℂ) - 1 ≠ 0 := by
  simpa [atkinTwoMatrix, denom_etaSL2, sub_eq_add_neg] using
    denom_ne_zero (atkinTwoMatrix 1) z

private theorem atkinThreeDenom_ne_zero (z : ℍ) : 2 * (z : ℂ) - 1 ≠ 0 := by
  simpa [atkinThreeMatrix, denom_etaSL2, sub_eq_add_neg] using
    denom_ne_zero (atkinThreeMatrix 2) z

private def etaScale : Fin 4 → ℕ := ![1, 2, 3, 6]
private def atkinTwoScale : Fin 4 → ℕ := ![2, 1, 6, 3]
private def atkinThreeScale : Fin 4 → ℕ := ![3, 6, 1, 2]
private def atkinTwoDenomFactor : Fin 4 → ℂ := ![2, 1, 2, 1]
private def atkinThreeDenomFactor : Fin 4 → ℂ := ![3, 3, 1, 1]

private theorem atkinTwoScale_pos (i : Fin 4) : 0 < atkinTwoScale i := by
  fin_cases i <;> decide

private theorem atkinThreeScale_pos (i : Fin 4) : 0 < atkinThreeScale i := by
  fin_cases i <;> decide

private theorem atkinTwo_argument (i : Fin 4) (z : ℍ) :
    ((atkinTwoMatrix i • scalePoint (atkinTwoScale i) (atkinTwoScale_pos i) z : ℍ) : ℂ) =
      (etaScale i : ℂ) * (levelSixAtkinLehnerTwo z : ℂ) := by
  have hd := atkinTwoDenom_ne_zero z
  have hD : 6 * (z : ℂ) - 2 ≠ 0 := by
    rw [show 6 * (z : ℂ) - 2 = 2 * (3 * (z : ℂ) - 1) by ring]
    exact mul_ne_zero (by norm_num) hd
  fin_cases i <;>
    norm_num only [atkinTwoMatrix, atkinTwoScale, etaScale, Matrix.cons_val_zero',
      Matrix.cons_val_succ', coe_etaSL2_smul, coe_scalePoint, coe_levelSixAtkinLehnerTwo,
      Nat.cast_ofNat, Nat.cast_one, Int.cast_ofNat, Int.cast_one, Int.cast_neg, one_mul]
  all_goals ring_nf at hd hD ⊢
  all_goals field_simp [hd, hD]
  all_goals ring

private theorem atkinThree_argument (i : Fin 4) (z : ℍ) :
    ((atkinThreeMatrix i • scalePoint (atkinThreeScale i) (atkinThreeScale_pos i) z : ℍ) : ℂ) =
      (etaScale i : ℂ) * (levelSixAtkinLehnerThree z : ℂ) := by
  have hd := atkinThreeDenom_ne_zero z
  have hD : 6 * (z : ℂ) - 3 ≠ 0 := by
    rw [show 6 * (z : ℂ) - 3 = 3 * (2 * (z : ℂ) - 1) by ring]
    exact mul_ne_zero (by norm_num) hd
  fin_cases i <;>
    norm_num only [atkinThreeMatrix, atkinThreeScale, etaScale, Matrix.cons_val_zero',
      Matrix.cons_val_succ', coe_etaSL2_smul, coe_scalePoint, coe_levelSixAtkinLehnerThree,
      Nat.cast_ofNat, Nat.cast_one, Int.cast_ofNat, Int.cast_one, Int.cast_neg, one_mul]
  all_goals ring_nf at hd hD ⊢
  all_goals field_simp [hd, hD]
  all_goals ring

private theorem atkinTwo_denom (i : Fin 4) (z : ℍ) :
    denom (atkinTwoMatrix i) (scalePoint (atkinTwoScale i) (atkinTwoScale_pos i) z) =
      atkinTwoDenomFactor i * (3 * (z : ℂ) - 1) := by
  fin_cases i <;>
    simp only [atkinTwoMatrix, atkinTwoScale, atkinTwoDenomFactor, Matrix.cons_val_zero',
      Matrix.cons_val_succ'] <;>
    rw [denom_etaSL2, coe_scalePoint] <;>
    push_cast <;> ring

private theorem atkinThree_denom (i : Fin 4) (z : ℍ) :
    denom (atkinThreeMatrix i) (scalePoint (atkinThreeScale i) (atkinThreeScale_pos i) z) =
      atkinThreeDenomFactor i * (2 * (z : ℂ) - 1) := by
  fin_cases i <;>
    simp only [atkinThreeMatrix, atkinThreeScale, atkinThreeDenomFactor, Matrix.cons_val_zero',
      Matrix.cons_val_succ'] <;>
    rw [denom_etaSL2, coe_scalePoint] <;>
    push_cast <;> ring

private theorem eta_fourth_atkinTwo (i : Fin 4) (z : ℍ) :
    η ((etaScale i : ℂ) * (levelSixAtkinLehnerTwo z : ℂ)) ^ 4 =
      etaFourthMultiplier (atkinTwoMatrix i) *
        (atkinTwoDenomFactor i * (3 * (z : ℂ) - 1)) ^ (2 : ℕ) *
        η ((atkinTwoScale i : ℂ) * z) ^ 4 := by
  have h := eta_fourth_transform (atkinTwoMatrix i)
    (scalePoint (atkinTwoScale i) (atkinTwoScale_pos i) z)
  rw [atkinTwo_argument, atkinTwo_denom, coe_scalePoint] at h
  exact h

private theorem eta_fourth_atkinThree (i : Fin 4) (z : ℍ) :
    η ((etaScale i : ℂ) * (levelSixAtkinLehnerThree z : ℂ)) ^ 4 =
      etaFourthMultiplier (atkinThreeMatrix i) *
        (atkinThreeDenomFactor i * (2 * (z : ℂ) - 1)) ^ (2 : ℕ) *
        η ((atkinThreeScale i : ℂ) * z) ^ 4 := by
  have h := eta_fourth_transform (atkinThreeMatrix i)
    (scalePoint (atkinThreeScale i) (atkinThreeScale_pos i) z)
  rw [atkinThree_argument, atkinThree_denom, coe_scalePoint] at h
  exact h

private theorem etaFourthMultiplier_eq_of_residues {g h : SL(2, ℤ)}
    (hs : etaSign g = etaSign h) (hc : etaCube g = etaCube h) :
    etaFourthMultiplier g = etaFourthMultiplier h := by
  simp only [etaFourthMultiplier, hs, hc]

private theorem eta_twelfth_atkinTwo (i : Fin 4) (z : ℍ) :
    η ((etaScale i : ℂ) * (levelSixAtkinLehnerTwo z : ℂ)) ^ 12 =
      (atkinTwoDenomFactor i * (3 * (z : ℂ) - 1)) ^ (6 : ℕ) *
        η ((atkinTwoScale i : ℂ) * z) ^ 12 := by
  have hs : etaSign (atkinTwoMatrix i) = 0 := by fin_cases i <;> decide
  have h := congrArg (fun x : ℂ ↦ x ^ (3 : ℕ)) (eta_fourth_atkinTwo i z)
  simpa only [mul_pow, etaFourthMultiplier_pow_three, hs, ZMod.val_zero, pow_zero,
    one_mul, ← pow_mul] using h

private theorem eta_twelfth_atkinThree (i : Fin 4) (z : ℍ) :
    η ((etaScale i : ℂ) * (levelSixAtkinLehnerThree z : ℂ)) ^ 12 =
      (-1 : ℂ) ^ (etaSign (atkinThreeMatrix i)).val *
        (atkinThreeDenomFactor i * (2 * (z : ℂ) - 1)) ^ (6 : ℕ) *
        η ((atkinThreeScale i : ℂ) * z) ^ 12 := by
  have h := congrArg (fun x : ℂ ↦ x ^ (3 : ℕ)) (eta_fourth_atkinThree i z)
  simpa only [mul_pow, etaFourthMultiplier_pow_three, ← pow_mul] using h

/-- The degree-two Atkin–Lehner map interchanges the two level-three arguments. -/
theorem levelThreeAnalyticT_atkinLehnerTwo (z : ℍ) :
    levelThreeAnalyticT (levelSixAtkinLehnerTwo z) =
      (η (2 * (z : ℂ)) / η (6 * (z : ℂ))) ^ 12 := by
  have h₀ := eta_twelfth_atkinTwo 0 z
  have h₂ := eta_twelfth_atkinTwo 2 z
  norm_num only [etaScale, atkinTwoScale, atkinTwoDenomFactor, Matrix.cons_val_zero,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ,
    Nat.cast_ofNat, Nat.cast_one,
    one_mul] at h₀ h₂
  simp only [levelThreeAnalyticT, div_pow, h₀, h₂]
  exact mul_div_mul_left _ _
    (pow_ne_zero 6 (mul_ne_zero (by norm_num) (atkinTwoDenom_ne_zero z)))

/-- The degree-three Atkin–Lehner map takes the level-three coordinate to its Fricke reciprocal. -/
theorem levelThreeAnalyticT_atkinLehnerThree (z : ℍ) :
    levelThreeAnalyticT (levelSixAtkinLehnerThree z) = 3 ^ (6 : ℕ) / levelThreeAnalyticT z := by
  have h₀ := eta_twelfth_atkinThree 0 z
  have h₂ := eta_twelfth_atkinThree 2 z
  have hs₀ : etaSign (atkinThreeMatrix 0) = 0 := by decide
  have hs₂ : etaSign (atkinThreeMatrix 2) = 0 := by decide
  norm_num only [etaScale, atkinThreeScale, atkinThreeDenomFactor, Matrix.cons_val_zero,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ,
    Nat.cast_ofNat, Nat.cast_one,
    hs₀, hs₂, ZMod.val_zero, pow_zero, one_mul] at h₀ h₂
  simp only [levelThreeAnalyticT, div_pow, h₀, h₂, mul_pow, mul_assoc]
  rw [mul_div_assoc, mul_div_mul_left _ _ (pow_ne_zero 6 (atkinThreeDenom_ne_zero z)),
    div_div_eq_mul_div, mul_div_assoc]

/-- The degree-two Atkin–Lehner map fixes the level-six eta coordinate. -/
theorem levelSixAnalyticU_atkinLehnerTwo (z : ℍ) :
    levelSixAnalyticU (levelSixAtkinLehnerTwo z) = levelSixAnalyticU z := by
  have h₀ := eta_fourth_atkinTwo 0 z
  have h₁ := eta_fourth_atkinTwo 1 z
  have h₂ := eta_fourth_atkinTwo 2 z
  have h₃ := eta_fourth_atkinTwo 3 z
  norm_num only [etaScale, atkinTwoScale, atkinTwoDenomFactor, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead,
    Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ, Nat.cast_ofNat, Nat.cast_one,
    one_mul] at h₀ h₁ h₂ h₃
  have hm₂ : etaFourthMultiplier (atkinTwoMatrix 2) = etaFourthMultiplier (atkinTwoMatrix 0) :=
    etaFourthMultiplier_eq_of_residues (by decide) (by decide)
  have hm₃ : etaFourthMultiplier (atkinTwoMatrix 3) = etaFourthMultiplier (atkinTwoMatrix 1) :=
    etaFourthMultiplier_eq_of_residues (by decide) (by decide)
  rw [hm₂] at h₂
  rw [hm₃] at h₃
  let C := (etaFourthMultiplier (atkinTwoMatrix 0) * (2 * (3 * (z : ℂ) - 1)) ^ 2) *
    (etaFourthMultiplier (atkinTwoMatrix 1) * (3 * (z : ℂ) - 1) ^ 2)
  have hD := atkinTwoDenom_ne_zero z
  have hC : C ≠ 0 := mul_ne_zero
    (mul_ne_zero (etaFourthMultiplier_ne_zero _) (pow_ne_zero _ (mul_ne_zero (by norm_num) hD)))
    (mul_ne_zero (etaFourthMultiplier_ne_zero _) (pow_ne_zero _ hD))
  simp only [levelSixAnalyticU, div_pow, mul_pow]
  rw [h₀, h₁, h₂, h₃]
  calc
    _ = (C * (η z ^ 4 * η (2 * (z : ℂ)) ^ 4)) /
        (C * (η (3 * (z : ℂ)) ^ 4 * η (6 * (z : ℂ)) ^ 4)) := by
      unfold C
      congr 1 <;> ac_rfl
    _ = _ := mul_div_mul_left _ _ hC

/-- The degree-three Atkin–Lehner map takes the level-six eta coordinate to `81 / U`. -/
theorem levelSixAnalyticU_atkinLehnerThree (z : ℍ) :
    levelSixAnalyticU (levelSixAtkinLehnerThree z) = 81 / levelSixAnalyticU z := by
  have h₀ := eta_fourth_atkinThree 0 z
  have h₁ := eta_fourth_atkinThree 1 z
  have h₂ := eta_fourth_atkinThree 2 z
  have h₃ := eta_fourth_atkinThree 3 z
  norm_num only [etaScale, atkinThreeScale, atkinThreeDenomFactor, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead,
    Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ, Nat.cast_ofNat, Nat.cast_one,
    one_mul] at h₀ h₁ h₂ h₃
  let C₀ := etaFourthMultiplier (atkinThreeMatrix 0) * etaFourthMultiplier (atkinThreeMatrix 1)
  let C₂ := etaFourthMultiplier (atkinThreeMatrix 2) * etaFourthMultiplier (atkinThreeMatrix 3)
  have hm : C₀ = C₂ := by
    unfold C₀ C₂
    rw [etaFourthMultiplier_mul_of_etaCube_neg (by decide :
        etaCube (atkinThreeMatrix 1) = -etaCube (atkinThreeMatrix 0)),
      etaFourthMultiplier_mul_of_etaCube_neg (by decide :
        etaCube (atkinThreeMatrix 3) = -etaCube (atkinThreeMatrix 2)),
      show etaSign (atkinThreeMatrix 0) = etaSign (atkinThreeMatrix 2) by decide,
      show etaSign (atkinThreeMatrix 1) = etaSign (atkinThreeMatrix 3) by decide]
  let C := C₂ * ((2 * (z : ℂ) - 1) ^ 2) ^ 2
  have hC : C ≠ 0 := mul_ne_zero
    (mul_ne_zero (etaFourthMultiplier_ne_zero _) (etaFourthMultiplier_ne_zero _))
    (pow_ne_zero _ (pow_ne_zero _ (atkinThreeDenom_ne_zero z)))
  simp only [levelSixAnalyticU, div_pow, mul_pow]
  rw [h₀, h₁, h₂, h₃]
  calc
    _ = ((81 * C) * (η (3 * (z : ℂ)) ^ 4 * η (6 * (z : ℂ)) ^ 4)) /
        (C * (η z ^ 4 * η (2 * (z : ℂ)) ^ 4)) := by
      have hprod : C₀ * ((3 * (2 * (z : ℂ) - 1)) ^ 2) ^ 2 = 81 * C := by
        rw [hm]
        unfold C
        ring
      congr 1
      · rw [← hprod]
        unfold C₀
        simp only [pow_two]
        ac_rfl
      · unfold C C₂
        simp only [pow_two]
        ac_rfl
    _ = 81 * ((η (3 * (z : ℂ)) ^ 4 * η (6 * (z : ℂ)) ^ 4) /
        (η z ^ 4 * η (2 * (z : ℂ)) ^ 4)) := by
      rw [mul_assoc, mul_div_assoc, mul_div_mul_left _ _ hC]
    _ = _ := by rw [div_div_eq_mul_div, ← mul_div_assoc]

/-- The level-six trace function is fixed by the degree-two Atkin–Lehner map. -/
theorem levelSixAnalyticJ_atkinLehnerTwo (z : ℍ) :
    levelSixAnalyticJ (levelSixAtkinLehnerTwo z) = levelSixAnalyticJ z := by
  simp only [levelSixAnalyticJ, levelSixAnalyticU_atkinLehnerTwo]

/-- The level-six trace function is fixed by the degree-three Atkin–Lehner map. -/
theorem levelSixAnalyticJ_atkinLehnerThree (z : ℍ) :
    levelSixAnalyticJ (levelSixAtkinLehnerThree z) = levelSixAnalyticJ z := by
  rw [levelSixAnalyticJ, levelSixAnalyticJ, levelSixAnalyticU_atkinLehnerThree]
  have hU := levelSixAnalyticU_ne_zero z
  field_simp [hU]
  ring

private theorem analyticT_mul_double_ne_zero (z : ℍ) : levelThreeAnalyticT z *
    (η (2 * (z : ℂ)) / η (6 * (z : ℂ))) ^ 12 ≠ 0 := by
  rw [levelThreeAnalyticT_mul_double]
  exact pow_ne_zero _ (levelSixAnalyticU_ne_zero z)

/-- The first analytic level-three coordinate does not vanish on the half-plane. -/
theorem levelThreeAnalyticT_ne_zero (z : ℍ) : levelThreeAnalyticT z ≠ 0 :=
  (mul_ne_zero_iff.mp (analyticT_mul_double_ne_zero z)).1

private theorem analyticT_double_ne_zero (z : ℍ) :
    (η (2 * (z : ℂ)) / η (6 * (z : ℂ))) ^ 12 ≠ 0 :=
  (mul_ne_zero_iff.mp (analyticT_mul_double_ne_zero z)).2

/-- The second level-three pullback is invariant under `Γ₀(6)`. -/
theorem levelThreeAnalyticT_double_smul (γ : SL(2, ℤ)) (hγ : (6 : ℤ) ∣ γ 1 0) (z : ℍ) :
    (η (2 * ((γ • z : ℍ) : ℂ)) / η (6 * ((γ • z : ℍ) : ℂ))) ^ 12 =
      (η (2 * (z : ℂ)) / η (6 * (z : ℂ))) ^ 12 := by
  apply mul_left_cancel₀ (levelThreeAnalyticT_ne_zero z)
  have h := levelThreeAnalyticT_mul_double (γ • z)
  rwa [levelThreeAnalyticT_smul γ ((by decide : (3 : ℤ) ∣ 6).trans hγ),
    levelSixAnalyticU_smul γ hγ, ← levelThreeAnalyticT_mul_double z] at h

/-- The degree-two Atkin–Lehner map takes the second level-three pullback to the first. -/
theorem levelThreeAnalyticT_double_atkinLehnerTwo (z : ℍ) :
    (η (2 * (levelSixAtkinLehnerTwo z : ℂ)) / η (6 * (levelSixAtkinLehnerTwo z : ℂ))) ^ 12 =
      levelThreeAnalyticT z := by
  apply mul_left_cancel₀ (analyticT_double_ne_zero z)
  have h := levelThreeAnalyticT_mul_double (levelSixAtkinLehnerTwo z)
  rwa [levelSixAnalyticU_atkinLehnerTwo, levelThreeAnalyticT_atkinLehnerTwo,
    ← levelThreeAnalyticT_mul_double z, mul_comm (levelThreeAnalyticT z)] at h

/-- The degree-three Atkin–Lehner map takes the second pullback to its Fricke reciprocal. -/
theorem levelThreeAnalyticT_double_atkinLehnerThree (z : ℍ) :
    (η (2 * (levelSixAtkinLehnerThree z : ℂ)) / η (6 * (levelSixAtkinLehnerThree z : ℂ))) ^ 12 =
      3 ^ (6 : ℕ) / (η (2 * (z : ℂ)) / η (6 * (z : ℂ))) ^ 12 := by
  have h := levelThreeAnalyticT_mul_double (levelSixAtkinLehnerThree z)
  rw [levelSixAnalyticU_atkinLehnerThree, levelThreeAnalyticT_atkinLehnerThree,
    div_pow (81 : ℂ), ← levelThreeAnalyticT_mul_double z] at h
  apply mul_left_cancel₀ (div_ne_zero (by norm_num : (3 : ℂ) ^ 6 ≠ 0)
    (levelThreeAnalyticT_ne_zero z))
  rw [h]
  rw [div_mul_div_comm]
  congr 1
  norm_num

/-- The Fricke map at level three, `z ↦ -1/(3z)`. -/
@[expose] noncomputable def levelThreeFricke (z : ℍ) : ℍ := S • scalePoint 3 (by decide) z

/-- Multiplying the level-three Fricke image by three gives the ordinary inversion. -/
theorem scalePoint_levelThreeFricke (z : ℍ) :
    scalePoint 3 (by decide) (levelThreeFricke z) = S • z := by
  apply UpperHalfPlane.ext
  simp only [levelThreeFricke, coe_scalePoint, modular_S_smul, inv_neg, Nat.cast_ofNat]
  field_simp [z.ne_zero]

/-- Inversion interchanges the two eta arguments and introduces the factor `3⁶`. -/
theorem levelThreeAnalyticT_fricke (z : ℍ) :
    levelThreeAnalyticT (levelThreeFricke z) = (3 : ℂ) ^ 6 / levelThreeAnalyticT z := by
  have hu := eta_twelfth_transform S (scalePoint 3 (by decide) z)
  have hd := eta_twelfth_transform S z
  have hS : etaSign S = 1 := by decide
  simp only [hS, ZMod.val_one, pow_one, denom_S] at hu hd
  have harg : 3 * (levelThreeFricke z : ℂ) = (S • z : ℍ) := by
    simpa only [coe_scalePoint, Nat.cast_ofNat] using
      congrArg UpperHalfPlane.coe (scalePoint_levelThreeFricke z)
  unfold levelThreeAnalyticT
  rw [harg, div_pow, div_pow, levelThreeFricke, hu, hd]
  simp only [coe_scalePoint, Nat.cast_ofNat]
  have h3 := ModularForm.eta_ne_zero (scalePoint 3 (by decide) z).coe_im_pos
  have h1 := ModularForm.eta_ne_zero z.coe_im_pos
  simp only [coe_scalePoint, Nat.cast_ofNat] at h3
  field_simp [z.ne_zero, h3, h1]

/-- The Fricke map at level six, `z ↦ -1/(6z)`. -/
noncomputable def levelSixFricke (z : ℍ) : ℍ := S • scalePoint 6 (by decide) z

@[simp] theorem coe_levelSixFricke (z : ℍ) :
    (levelSixFricke z : ℂ) = -((6 : ℂ) * z)⁻¹ := by
  rw [levelSixFricke, modular_S_smul]
  simp only [inv_neg]
  rfl

/-- The chosen Atkin–Lehner representatives compose to the Fricke map after translation. -/
theorem levelSixFricke_eq_atkinLehner_comp (z : ℍ) :
    levelSixFricke z = levelSixAtkinLehnerTwo (levelSixAtkinLehnerThree (T • z)) := by
  apply UpperHalfPlane.ext
  simp only [coe_levelSixFricke, coe_levelSixAtkinLehnerTwo, coe_levelSixAtkinLehnerThree,
    modular_T_smul, UpperHalfPlane.coe_vadd, Complex.ofReal_one]
  have h := atkinThreeDenom_ne_zero ((1 : ℝ) +ᵥ z)
  simp only [UpperHalfPlane.coe_vadd, Complex.ofReal_one] at h
  have hD : (6 : ℂ) * (1 + (z : ℂ)) - 3 ≠ 0 := by
    rw [show (6 : ℂ) * (1 + (z : ℂ)) - 3 = 3 * (2 * (1 + (z : ℂ)) - 1) by ring]
    exact mul_ne_zero (by norm_num) h
  have hN : 2 * ((3 * (1 + (z : ℂ)) - 2) / (6 * (1 + (z : ℂ)) - 3)) - 1 =
      -1 / (6 * (1 + (z : ℂ)) - 3) := by
    ring_nf at hD ⊢
    field_simp [hD]
    ring
  have hB : 6 * ((3 * (1 + (z : ℂ)) - 2) / (6 * (1 + (z : ℂ)) - 3)) - 2 =
      6 * (z : ℂ) / (6 * (1 + (z : ℂ)) - 3) := by field_simp [hD]; ring
  rw [hN, hB]
  field_simp [hD, z.ne_zero]

end NewmanParity
