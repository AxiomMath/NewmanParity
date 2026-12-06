module

public import NewmanParity.JacobiGenerators
public import Mathlib.NumberTheory.ModularForms.Basic
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The integral modular transformations of the two index-one Jacobi generators. -/

public section

open Complex UpperHalfPlane ModularGroup
open scoped MatrixGroups Real

namespace NewmanParity

/-- The lower-row denominator of an integral modular matrix. -/
@[expose] def jacobiDenom (γ : SL(2, ℤ)) (z : ℍ) : ℂ := (γ 1 0 : ℂ) * z + (γ 1 1 : ℂ)

theorem jacobiDenom_eq (γ : SL(2, ℤ)) (z : ℍ) : jacobiDenom γ z = denom γ z :=
  (ModularGroup.denom_apply γ z).symm

theorem jacobiDenom_ne_zero (γ : SL(2, ℤ)) (z : ℍ) : jacobiDenom γ z ≠ 0 := by
  rw [jacobiDenom_eq]
  exact denom_ne_zero γ z

private theorem c_mul_S_left (γ : SL(2, ℤ)) : (S * γ) 1 0 = γ 0 0 := by
  simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

theorem c_mul_T_left (γ : SL(2, ℤ)) : (T * γ) 1 0 = γ 1 0 := by
  simp

private theorem denom_mul_S_left (γ : SL(2, ℤ)) (z : ℍ) :
    jacobiDenom (S * γ) z = (γ 0 0 : ℂ) * z + (γ 0 1 : ℂ) := by
  unfold jacobiDenom
  simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

theorem denom_mul_T_left (γ : SL(2, ℤ)) (z : ℍ) :
    jacobiDenom (T * γ) z = jacobiDenom γ z := by
  unfold jacobiDenom
  simp

private theorem coe_smul_eq_denom_S_div (γ : SL(2, ℤ)) (z : ℍ) :
    ((γ • z : ℍ) : ℂ) = jacobiDenom (S * γ) z / jacobiDenom γ z := by
  rw [coe_specialLinearGroup_apply, denom_mul_S_left, jacobiDenom]
  rfl

/-- The denominators factor when inversion is composed on the left. -/
theorem jacobi_inversion_factors (γ : SL(2, ℤ)) (z : ℍ) :
    ((γ • z : ℍ) : ℂ) * jacobiDenom γ z = jacobiDenom (S * γ) z := by
  rw [coe_smul_eq_denom_S_div, div_mul_cancel₀ _ (jacobiDenom_ne_zero γ z)]

/-- The quadratic elliptic factors compose under left multiplication by `S`. -/
theorem jacobi_exp_inversion (γ : SL(2, ℤ)) (z : ℍ) (u : ℂ) :
    π * I * (u / jacobiDenom γ z) ^ 2 / (γ • z : ℍ) +
        π * I * (γ 1 0 : ℂ) * u ^ 2 / jacobiDenom γ z =
      π * I * ((S * γ) 1 0 : ℂ) * u ^ 2 / jacobiDenom (S * γ) z := by
  have hd : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using γ.det_coe
  have hdc : (γ 0 0 : ℂ) * (γ 1 1 : ℂ) - (γ 0 1 : ℂ) * (γ 1 0 : ℂ) = 1 := by
    exact_mod_cast hd
  rw [c_mul_S_left, coe_smul_eq_denom_S_div]
  field_simp [jacobiDenom_ne_zero]
  rw [denom_mul_S_left, jacobiDenom]
  linear_combination -(u ^ 2) * hdc

private theorem jacobi_transform_of_generators (F : ℂ → ℂ → ℂ) (k : ℤ) (m : ℕ)
    (hT : ∀ τ u : ℂ, F (τ + 1) u = F τ u)
    (hS : ∀ (z : ℍ) (u : ℂ), F (-1 / (z : ℂ)) (u / z) =
      (z : ℂ) ^ k * exp (2 * m * (π * I * u ^ 2 / z)) * F z u)
    (γ : SL(2, ℤ)) (z : ℍ) (u : ℂ) :
    F (γ • z : ℍ) (u / jacobiDenom γ z) =
      jacobiDenom γ z ^ k * exp (2 * m * (π * I * (γ 1 0 : ℂ) * u ^ 2 / jacobiDenom γ z)) *
        F z u := by
  induction γ using (FixedDetMatrices.induction_on one_ne_zero) with
  | h0 A ha hc _ hd =>
    rw [FixedDetMatrices.reps_one_id A ha hc hd]
    simp [jacobiDenom, Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]
  | hS B ih =>
    let δ : SL(2, ℤ) := B
    let w : ℍ := δ • z
    change F (δ • z : ℍ) (u / jacobiDenom δ z) =
      jacobiDenom δ z ^ k * exp (2 * m * (π * I * (δ 1 0 : ℂ) * u ^ 2 / jacobiDenom δ z)) *
        F z u at ih
    change F ((S * δ) • z : ℍ) (u / jacobiDenom (S * δ) z) =
      jacobiDenom (S * δ) z ^ k *
        exp (2 * m * (π * I * ((S * δ) 1 0 : ℂ) * u ^ 2 / jacobiDenom (S * δ) z)) * F z u
    have hS' : ((S • w : ℍ) : ℂ) = -1 / (w : ℂ) := by
      rw [UpperHalfPlane.modular_S_smul]
      change (-(w : ℂ))⁻¹ = _
      rw [inv_neg, neg_div, one_div]
    have hu : u / jacobiDenom (S * δ) z = (u / jacobiDenom δ z) / (w : ℂ) := by
      rw [← jacobi_inversion_factors]
      field_simp [jacobiDenom_ne_zero, w.ne_zero]
      rfl
    have hfactor : (w : ℂ) ^ k * jacobiDenom δ z ^ k = jacobiDenom (S * δ) z ^ k := by
      rw [← mul_zpow, jacobi_inversion_factors]
    have he := jacobi_exp_inversion δ z u
    rw [mul_smul, hu]
    change F ((S • w : ℍ) : ℂ) ((u / jacobiDenom δ z) / (w : ℂ)) = _
    rw [hS', hS, ih]
    simp only [← mul_assoc]
    have hexp := congrArg (fun x : ℂ ↦ exp (2 * (m : ℂ) * x)) he
    rw [mul_add, exp_add] at hexp
    rw [mul_right_comm ((w : ℂ) ^ k), hfactor, mul_assoc (jacobiDenom (S * δ) z ^ k), hexp]
  | hT B ih =>
    let δ : SL(2, ℤ) := B
    change F (δ • z : ℍ) (u / jacobiDenom δ z) =
      jacobiDenom δ z ^ k * exp (2 * m * (π * I * (δ 1 0 : ℂ) * u ^ 2 / jacobiDenom δ z)) *
        F z u at ih
    change F ((T * δ) • z : ℍ) (u / jacobiDenom (T * δ) z) =
      jacobiDenom (T * δ) z ^ k *
        exp (2 * m * (π * I * ((T * δ) 1 0 : ℂ) * u ^ 2 / jacobiDenom (T * δ) z)) * F z u
    rw [c_mul_T_left, denom_mul_T_left, mul_smul, UpperHalfPlane.modular_T_smul]
    simpa only [UpperHalfPlane.coe_vadd, ofReal_one, add_comm (1 : ℂ), hT] using ih

/-- The full `SL(2, ℤ)` transformation of `a`, of weight `-2` and index `1`. -/
theorem jacobiGeneratorA_transform (γ : SL(2, ℤ)) (z : ℍ) (u : ℂ) :
    jacobiGeneratorA (γ • z : ℍ) (u / denom γ z) =
      denom γ z ^ (-2 : ℤ) * exp (2 * (π * I * (γ 1 0 : ℂ) * u ^ 2 / denom γ z)) *
        jacobiGeneratorA z u := by
  have hs (w : ℍ) (v : ℂ) : jacobiGeneratorA (-1 / (w : ℂ)) (v / w) =
      (w : ℂ) ^ (-2 : ℤ) * exp (2 * (1 : ℕ) * (π * I * v ^ 2 / w)) *
        jacobiGeneratorA w v := by
    rw [show (2 : ℂ) * (1 : ℕ) * (π * I * v ^ 2 / w) = 2 * π * I * v ^ 2 / w by push_cast; ring]
    exact jacobiGeneratorA_inversion w v
  simpa only [jacobiDenom_eq, Nat.cast_one, mul_one] using
    jacobi_transform_of_generators jacobiGeneratorA (-2) 1 jacobiGeneratorA_add_one hs γ z u

/-- The full `SL(2, ℤ)` transformation of `b`, of weight `0` and index `1`. -/
theorem jacobiGeneratorB_transform (γ : SL(2, ℤ)) (z : ℍ) (u : ℂ) :
    jacobiGeneratorB (γ • z : ℍ) (u / denom γ z) =
      exp (2 * (π * I * (γ 1 0 : ℂ) * u ^ 2 / denom γ z)) * jacobiGeneratorB z u := by
  have hs (w : ℍ) (v : ℂ) : jacobiGeneratorB (-1 / (w : ℂ)) (v / w) =
      (w : ℂ) ^ (0 : ℤ) * exp (2 * (1 : ℕ) * (π * I * v ^ 2 / w)) *
        jacobiGeneratorB w v := by
    rw [show (2 : ℂ) * (1 : ℕ) * (π * I * v ^ 2 / w) = 2 * π * I * v ^ 2 / w by push_cast; ring,
      zpow_zero, one_mul]
    exact jacobiGeneratorB_inversion w v
  simpa only [jacobiDenom_eq, Nat.cast_one, zpow_zero, one_mul, mul_one] using
    jacobi_transform_of_generators jacobiGeneratorB 0 1 jacobiGeneratorB_add_one hs γ z u

end NewmanParity
