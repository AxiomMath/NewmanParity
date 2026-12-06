module

public import NewmanParity.ThetaTransformation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Two-variable theta functions with characteristics

These characteristic shifts of the actual Jacobi theta sum have exact
translation and inversion laws. Squaring a half-integral characteristic
removes the signs under integral elliptic translations.
-/

public section

open Complex UpperHalfPlane
open scoped Real

namespace NewmanParity

/-- The theta function of characteristic `(a,b)`, with elliptic argument `u`. -/
@[expose] noncomputable def jacobiCharacteristic (a b : ℂ) (τ u : ℂ) : ℂ :=
  exp (π * I * (a ^ 2 * τ + 2 * a * (u + b))) * jacobiTheta₂ (u + a * τ + b) τ

/-- Adding an integer to the second characteristic changes only a constant phase. -/
theorem jacobiCharacteristic_shift_b (a b τ u : ℂ) (k : ℤ) :
    jacobiCharacteristic a (b + k) τ u =
      exp (2 * π * I * a * (k : ℂ)) * jacobiCharacteristic a b τ u := by
  have hp (w : ℂ) : jacobiTheta₂ (w + k) τ = jacobiTheta₂ w τ := by
    unfold jacobiTheta₂
    refine tsum_congr fun n ↦ ?_
    rw [jacobiTheta₂_term, jacobiTheta₂_term,
      show 2 * π * I * (n : ℂ) * (w + k) + π * I * (n : ℂ) ^ 2 * τ =
        (2 * π * I * (n : ℂ) * w + π * I * (n : ℂ) ^ 2 * τ) +
          (n * k : ℤ) * (2 * π * I) by push_cast; ring,
      exp_add, exp_intCast_mul, exp_two_pi_mul_I, one_zpow, mul_one]
  rw [jacobiCharacteristic, jacobiCharacteristic,
    show u + a * τ + (b + k) = (u + a * τ + b) + k by ring, hp,
    show π * I * (a ^ 2 * τ + 2 * a * (u + (b + k))) =
      2 * π * I * a * k + π * I * (a ^ 2 * τ + 2 * a * (u + b)) by ring,
    exp_add, mul_assoc]

/-- Translation in the modular variable changes the second characteristic. -/
theorem jacobiCharacteristic_add_one (a b τ u : ℂ) :
    jacobiCharacteristic a b (τ + 1) u =
      exp (-π * I * (a ^ 2 + a)) * jacobiCharacteristic a (b + a + 1 / 2) τ u := by
  rw [jacobiCharacteristic, jacobiCharacteristic, jacobiTheta₂_add_one_right,
    show u + a * (τ + 1) + b + 1 / 2 = u + a * τ + (b + a + 1 / 2) by ring,
    show π * I * (a ^ 2 * (τ + 1) + 2 * a * (u + b)) =
      -π * I * (a ^ 2 + a) + π * I * (a ^ 2 * τ + 2 * a * (u + (b + a + 1 / 2))) by ring,
    exp_add, mul_assoc]

private theorem thetaPoisson_factor_ne_zero (τ : ℍ) :
    (-I * (τ : ℂ)) ^ (1 / 2 : ℂ) ≠ 0 := by
  exact (cpow_eq_zero_iff ..).not.mpr fun h ↦
    mul_ne_zero (neg_ne_zero.mpr I_ne_zero) τ.ne_zero h.1

private theorem jacobiTheta₂_inversion (τ : ℍ) (w : ℂ) :
    jacobiTheta₂ (w / (τ : ℂ)) (-1 / (τ : ℂ)) =
      (-I * (τ : ℂ)) ^ (1 / 2 : ℂ) * exp (π * I * w ^ 2 / (τ : ℂ)) * jacobiTheta₂ w τ := by
  have h := jacobiTheta₂_functional_equation w (τ : ℂ)
  rw [show -π * I * w ^ 2 / (τ : ℂ) = -(π * I * w ^ 2 / (τ : ℂ)) by ring,
    exp_neg] at h
  symm
  conv_lhs => rw [h]
  field_simp [thetaPoisson_factor_ne_zero τ, exp_ne_zero]

/-- Inversion swaps the characteristics, negates the new second characteristic,
and contributes the usual Poisson and quadratic elliptic factors. -/
theorem jacobiCharacteristic_inversion (τ : ℍ) (a b u : ℂ) :
    jacobiCharacteristic a b (-1 / (τ : ℂ)) (u / (τ : ℂ)) =
      (-I * (τ : ℂ)) ^ (1 / 2 : ℂ) * exp (π * I * u ^ 2 / (τ : ℂ)) *
        exp (2 * π * I * a * b) * jacobiCharacteristic b (-a) τ u := by
  let w : ℂ := u + b * (τ : ℂ) - a
  have hw : u / (τ : ℂ) + a * (-1 / (τ : ℂ)) + b = w / (τ : ℂ) := by
    dsimp only [w]
    field_simp [τ.ne_zero]
    ring
  rw [jacobiCharacteristic, jacobiCharacteristic, hw, jacobiTheta₂_inversion]
  have hw' : w = u + b * (τ : ℂ) + (-a) := by simp only [w, sub_eq_add_neg]
  rw [← hw']
  have hp : π * I * (a ^ 2 * (-1 / (τ : ℂ)) + 2 * a * (u / (τ : ℂ) + b)) +
      π * I * w ^ 2 / (τ : ℂ) = π * I * u ^ 2 / (τ : ℂ) + 2 * π * I * a * b +
        π * I * (b ^ 2 * (τ : ℂ) + 2 * b * (u + -a)) := by
    dsimp only [w]
    field_simp [τ.ne_zero]
    ring
  have he := congrArg exp hp
  simp only [exp_add] at he
  linear_combination ((-I * (τ : ℂ)) ^ (1 / 2 : ℂ)) * jacobiTheta₂ w τ * he

private theorem jacobiTheta₂_int_elliptic (τ w : ℂ) (k l : ℤ) :
    jacobiTheta₂ (w + (k : ℂ) * τ + (l : ℂ)) τ =
      exp (-π * I * ((k : ℂ) ^ 2 * τ + 2 * (k : ℂ) * w)) * jacobiTheta₂ w τ := by
  conv_rhs => rw [jacobiTheta₂, ← tsum_mul_left, ← (Equiv.addRight k).tsum_eq]
  unfold jacobiTheta₂
  refine tsum_congr fun n ↦ ?_
  simp only [jacobiTheta₂_term, Equiv.coe_addRight, Int.cast_add, ← exp_add]
  rw [show 2 * π * I * (n : ℂ) * (w + (k : ℂ) * τ + (l : ℂ)) +
      π * I * (n : ℂ) ^ 2 * τ =
    (-π * I * ((k : ℂ) ^ 2 * τ + 2 * (k : ℂ) * w) +
      (2 * π * I * ((n : ℂ) + (k : ℂ)) * w + π * I * ((n : ℂ) + (k : ℂ)) ^ 2 * τ)) +
        ((n * l : ℤ) : ℂ) * (2 * π * I) by push_cast; ring,
    exp_add, exp_intCast_mul, exp_two_pi_mul_I, one_zpow, mul_one]

/-- Translation in the elliptic variable gives the lattice phase and the quadratic factor. -/
theorem jacobiCharacteristic_elliptic (a b τ u : ℂ) (k l : ℤ) :
    jacobiCharacteristic a b τ (u + (k : ℂ) * τ + (l : ℂ)) =
      exp (2 * π * I * (a * (l : ℂ) - b * (k : ℂ))) *
        exp (-π * I * ((k : ℂ) ^ 2 * τ + 2 * (k : ℂ) * u)) *
          jacobiCharacteristic a b τ u := by
  rw [jacobiCharacteristic, jacobiCharacteristic,
    show u + (k : ℂ) * τ + (l : ℂ) + a * τ + b = u + a * τ + b + (k : ℂ) * τ + l by ring,
    jacobiTheta₂_int_elliptic]
  simp only [← mul_assoc, ← exp_add]
  congr 2
  ring

/-- For the square of a theta function with half-integral characteristics, the lattice phase
is trivial and the resulting elliptic transformation is of index one. -/
theorem jacobiCharacteristic_sq_elliptic (a b k l : ℤ) (τ u : ℂ) :
    jacobiCharacteristic ((a : ℂ) / 2) ((b : ℂ) / 2) τ (u + (k : ℂ) * τ + (l : ℂ)) ^ 2 =
      exp (-(2 : ℂ) * π * I * ((k : ℂ) ^ 2 * τ + 2 * (k : ℂ) * u)) *
        jacobiCharacteristic ((a : ℂ) / 2) ((b : ℂ) / 2) τ u ^ 2 := by
  rw [jacobiCharacteristic_elliptic, mul_pow, mul_pow, ← exp_natCast_mul, ← exp_natCast_mul,
    show ((2 : ℕ) : ℂ) * (2 * π * I * ((a : ℂ) / 2 * (l : ℂ) - (b : ℂ) / 2 * (k : ℂ))) =
      ((a * l - b * k : ℤ) : ℂ) * (2 * π * I) by push_cast; ring,
    exp_intCast_mul, exp_two_pi_mul_I, one_zpow, one_mul]
  push_cast
  ring_nf

end NewmanParity
