module

public import NewmanParity.JacobiCharacteristics
public import Mathlib.NumberTheory.ModularForms.DedekindEta
import NewmanParity.EtaMultiplier
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The index-one Jacobi generators

The functions called `a` and `b` in Zagier's trace theorem are defined by
actual theta functions. Their elliptic and generator transformations below
use the same phases and normalization as those theta functions.
-/

public section

open Complex UpperHalfPlane ModularForm ModularGroup
open scoped MatrixGroups ModularForm Real

namespace NewmanParity

/-- The classical weight `-2`, index `1` generator `-ϑ₁²/η⁶`. -/
@[expose] noncomputable def jacobiGeneratorA (τ u : ℂ) : ℂ :=
  -(jacobiCharacteristic (1 / 2) (1 / 2) τ u) ^ 2 / η τ ^ 6

private noncomputable def jacobiRatioSq (a b τ u : ℂ) : ℂ :=
  (jacobiCharacteristic a b τ u / jacobiCharacteristic a b τ 0) ^ 2

/-- The classical weight `0`, index `1` generator, the sum of three even theta ratios. -/
noncomputable def jacobiGeneratorB (τ u : ℂ) : ℂ :=
  4 * (jacobiRatioSq (1 / 2) 0 τ u + jacobiRatioSq 0 0 τ u + jacobiRatioSq 0 (1 / 2) τ u)

/-- The explicit expression in the three even characteristics, with no choice of phases. -/
theorem jacobiGeneratorB_eq (τ u : ℂ) :
    jacobiGeneratorB τ u = 4 *
      ((jacobiCharacteristic (1 / 2) 0 τ u / jacobiCharacteristic (1 / 2) 0 τ 0) ^ 2 +
       (jacobiCharacteristic 0 0 τ u / jacobiCharacteristic 0 0 τ 0) ^ 2 +
       (jacobiCharacteristic 0 (1 / 2) τ u / jacobiCharacteristic 0 (1 / 2) τ 0) ^ 2) := by
  simp only [jacobiGeneratorB, jacobiRatioSq]

private theorem jacobiRatioSq_shift_b (a b τ u : ℂ) (k : ℤ) :
    jacobiRatioSq a (b + k) τ u = jacobiRatioSq a b τ u := by
  rw [jacobiRatioSq, jacobiCharacteristic_shift_b, jacobiCharacteristic_shift_b,
    mul_div_mul_left _ _ (exp_ne_zero _), jacobiRatioSq]

private theorem jacobiRatioSq_add_one (a b τ u : ℂ) :
    jacobiRatioSq a b (τ + 1) u = jacobiRatioSq a (b + a + 1 / 2) τ u := by
  rw [jacobiRatioSq, jacobiCharacteristic_add_one, jacobiCharacteristic_add_one,
    mul_div_mul_left _ _ (exp_ne_zero _), jacobiRatioSq]

private theorem jacobiRatioSq_inversion (τ : ℍ) (a b u : ℂ) :
    jacobiRatioSq a b (-1 / (τ : ℂ)) (u / (τ : ℂ)) =
      exp (2 * π * I * u ^ 2 / (τ : ℂ)) * jacobiRatioSq b (-a) τ u := by
  have hroot : (-I * (τ : ℂ)) ^ (1 / 2 : ℂ) ≠ 0 := by
    exact (cpow_eq_zero_iff ..).not.mpr fun h ↦
      mul_ne_zero (neg_ne_zero.mpr I_ne_zero) τ.ne_zero h.1
  rw [jacobiRatioSq, jacobiRatioSq, jacobiCharacteristic_inversion]
  rw [show (0 : ℂ) = 0 / (τ : ℂ) by simp, jacobiCharacteristic_inversion]
  simp only [zero_div, zero_pow (by decide : 2 ≠ 0), mul_zero, exp_zero, mul_one]
  rw [show (-I * (τ : ℂ)) ^ (1 / 2 : ℂ) * exp (π * I * u ^ 2 / (τ : ℂ)) *
      exp (2 * π * I * a * b) * jacobiCharacteristic b (-a) τ u =
    ((-I * (τ : ℂ)) ^ (1 / 2 : ℂ) * exp (2 * π * I * a * b)) *
      (exp (π * I * u ^ 2 / (τ : ℂ)) * jacobiCharacteristic b (-a) τ u) by ring,
    mul_div_mul_left _ _ (mul_ne_zero hroot (exp_ne_zero _)), mul_div_assoc, mul_pow,
    ← exp_natCast_mul]
  push_cast
  ring_nf

/-- `b` is invariant under modular translation. -/
theorem jacobiGeneratorB_add_one (τ u : ℂ) :
    jacobiGeneratorB (τ + 1) u = jacobiGeneratorB τ u := by
  simp only [jacobiGeneratorB, jacobiRatioSq_add_one, zero_add]
  rw [show (1 / 2 + 1 / 2 : ℂ) = 0 + (1 : ℤ) by norm_num,
    jacobiRatioSq_shift_b, show (1 / 2 + 0 + 1 / 2 : ℂ) = 0 + (1 : ℤ) by norm_num,
    jacobiRatioSq_shift_b]
  ring

/-- `b` transforms under modular inversion with the weight-zero, index-one factor. -/
theorem jacobiGeneratorB_inversion (τ : ℍ) (u : ℂ) :
    jacobiGeneratorB (-1 / (τ : ℂ)) (u / (τ : ℂ)) =
      exp (2 * π * I * u ^ 2 / (τ : ℂ)) * jacobiGeneratorB τ u := by
  simp only [jacobiGeneratorB, jacobiRatioSq_inversion, neg_zero]
  rw [show (-(1 / 2) : ℂ) = 1 / 2 + (-1 : ℤ) by norm_num, jacobiRatioSq_shift_b]
  ring

/-- `a` is invariant under modular translation. -/
theorem jacobiGeneratorA_add_one (τ u : ℂ) :
    jacobiGeneratorA (τ + 1) u = jacobiGeneratorA τ u := by
  rw [jacobiGeneratorA, jacobiGeneratorA, eta_translate_one, jacobiCharacteristic_add_one,
    show (1 / 2 + 1 / 2 + 1 / 2 : ℂ) = 1 / 2 + (1 : ℤ) by norm_num,
    jacobiCharacteristic_shift_b]
  push_cast
  rw [← mul_assoc, ← exp_add,
    show -π * I * ((1 / 2 : ℂ) ^ 2 + 1 / 2) + 2 * π * I * (1 / 2) * 1 =
      π * I / 4 by ring, mul_pow, mul_pow, ← exp_natCast_mul, ← exp_natCast_mul]
  push_cast
  rw [show (2 : ℂ) * (π * I / 4) = π / 2 * I by ring,
    show (6 : ℂ) * (2 * π * I / 24) = π / 2 * I by ring,
    neg_div, mul_div_mul_left _ _ (exp_ne_zero _), ← neg_div]

private theorem jacobiSqrt_sq (z : ℂ) : (sqrt z) ^ 2 = z := by
  rw [sqrt, ← cpow_mul_nat, show (2⁻¹ : ℂ) * (2 : ℕ) = 1 by norm_num, cpow_one]

private theorem eta_inversion_pow_six (τ : ℍ) :
    η (-1 / (τ : ℂ)) ^ 6 = (I * (τ : ℂ) ^ 3) * η τ ^ 6 := by
  have he := eta_comp_eq_csqrt_I_inv τ.coe_im_pos
  change η (-1 / (τ : ℂ)) = (sqrt I)⁻¹ * (sqrt τ * η τ) at he
  rw [he, mul_pow, mul_pow, inv_pow,
    show (sqrt I) ^ 6 = I ^ 3 by rw [show (6 : ℕ) = 2 * 3 by decide, pow_mul, jacobiSqrt_sq],
    show (sqrt (τ : ℂ)) ^ 6 = (τ : ℂ) ^ 3 by
      rw [show (6 : ℕ) = 2 * 3 by decide, pow_mul, jacobiSqrt_sq],
    pow_succ I 2, I_sq, neg_one_mul, inv_neg,
    show I⁻¹ = -I by exact inv_eq_of_mul_eq_one_right (by rw [mul_neg, ← sq, I_sq, neg_neg]),
    neg_neg]
  ring

/-- `a` transforms under modular inversion with the weight-`-2`, index-one factor. -/
theorem jacobiGeneratorA_inversion (τ : ℍ) (u : ℂ) :
    jacobiGeneratorA (-1 / (τ : ℂ)) (u / (τ : ℂ)) =
      (τ : ℂ) ^ (-2 : ℤ) * exp (2 * π * I * u ^ 2 / (τ : ℂ)) * jacobiGeneratorA τ u := by
  rw [jacobiGeneratorA, jacobiGeneratorA, eta_inversion_pow_six,
    jacobiCharacteristic_inversion,
    show (-(1 / 2) : ℂ) = 1 / 2 + (-1 : ℤ) by norm_num, jacobiCharacteristic_shift_b]
  push_cast
  rw [show 2 * π * I * (1 / 2) * (1 / 2) = π / 2 * I by ring, exp_pi_div_two_mul_I,
    show 2 * π * I * (1 / 2) * (-1) = -(π * I) by ring, exp_neg, exp_pi_mul_I,
    inv_neg, inv_one]
  simp only [mul_pow, neg_sq, one_pow, I_sq]
  rw [← cpow_mul_nat, show (1 / 2 : ℂ) * (2 : ℕ) = 1 by norm_num, cpow_one,
    ← exp_natCast_mul]
  push_cast
  rw [show (2 : ℂ) * (π * I * u ^ 2 / (τ : ℂ)) = 2 * π * I * u ^ 2 / (τ : ℂ) by ring,
    zpow_neg, zpow_ofNat]
  field_simp [I_ne_zero, τ.ne_zero, eta_ne_zero τ.coe_im_pos]

private theorem jacobiRatioSq_elliptic (a b k l : ℤ) (τ u : ℂ) :
    jacobiRatioSq ((a : ℂ) / 2) ((b : ℂ) / 2) τ (u + (k : ℂ) * τ + (l : ℂ)) =
      exp (-(2 : ℂ) * π * I * ((k : ℂ) ^ 2 * τ + 2 * (k : ℂ) * u)) *
        jacobiRatioSq ((a : ℂ) / 2) ((b : ℂ) / 2) τ u := by
  rw [jacobiRatioSq, jacobiRatioSq, div_pow, div_pow,
    jacobiCharacteristic_sq_elliptic, mul_div_assoc]

/-- The elliptic transformation of `a` has index one. -/
theorem jacobiGeneratorA_elliptic (τ u : ℂ) (k l : ℤ) :
    jacobiGeneratorA τ (u + (k : ℂ) * τ + (l : ℂ)) =
      exp (-(2 : ℂ) * π * I * ((k : ℂ) ^ 2 * τ + 2 * (k : ℂ) * u)) * jacobiGeneratorA τ u := by
  unfold jacobiGeneratorA
  rw [show (1 : ℂ) / 2 = ((1 : ℤ) : ℂ) / 2 by norm_num,
    jacobiCharacteristic_sq_elliptic, ← mul_neg, mul_div_assoc]

/-- The elliptic transformation of `b` has index one. -/
theorem jacobiGeneratorB_elliptic (τ u : ℂ) (k l : ℤ) :
    jacobiGeneratorB τ (u + (k : ℂ) * τ + (l : ℂ)) =
      exp (-(2 : ℂ) * π * I * ((k : ℂ) ^ 2 * τ + 2 * (k : ℂ) * u)) * jacobiGeneratorB τ u := by
  unfold jacobiGeneratorB
  rw [show (1 : ℂ) / 2 = ((1 : ℤ) : ℂ) / 2 by norm_num,
    show (0 : ℂ) = ((0 : ℤ) : ℂ) / 2 by norm_num]
  simp only [jacobiRatioSq_elliptic]
  ring

end NewmanParity
