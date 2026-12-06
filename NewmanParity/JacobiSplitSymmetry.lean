module

public import NewmanParity.JacobiSplitScalar
import all NewmanParity.JacobiEllipticCoefficients
import Mathlib.Tactic.Ring

/-!
# Symmetries of the split Jacobi components

The central element of the modular group makes the elliptic dependence even.
Consequently opposite residues have the same normalized coefficient functions.
-/

public section

open Complex UpperHalfPlane ModularGroup ModularForm
open scoped MatrixGroups Real ModularForm

namespace NewmanParity

/-- The weight-two function is even in the elliptic argument, by the action of `-I`. -/
theorem zagierJacobiSix_neg_elliptic (τ : ℍ) (u : ℂ) :
    zagierJacobiSix τ (-u) = zagierJacobiSix τ u := by
  have h := zagierJacobiSix_transform (-1 : SL(2, ℤ)) τ u
  have hd : jacobiDenom (-1 : SL(2, ℤ)) τ = -1 := by simp [jacobiDenom]
  rw [← jacobiDenom_eq, hd, show (-1 : SL(2, ℤ)) • τ = τ by rw [SL_neg_smul, one_smul]] at h
  simpa [div_neg] using h

/-- Opposite indices have the same actual period integral. -/
theorem zagierJacobiSixEllipticCoeff_neg (τ : ℍ) (r : ℤ) :
    zagierJacobiSixEllipticCoeff τ (-r) = zagierJacobiSixEllipticCoeff τ r := by
  rw [zagierJacobiSixEllipticCoeff, zagierJacobiSixEllipticCoeff]
  calc
    _ = ∫ x : ℝ in 0..1, ellipticCoeffIntegrand τ r ((1 - x : ℝ) : ℂ) := by
      apply intervalIntegral.integral_congr
      intro x _
      change ellipticCoeffIntegrand τ (-r) (x : ℂ) =
        ellipticCoeffIntegrand τ r (((1 - x : ℝ) : ℂ))
      rw [ofReal_sub, ofReal_one, sub_eq_neg_add, ellipticCoeffIntegrand_periodic τ,
        ellipticCoeffIntegrand, ellipticCoeffIntegrand, zagierJacobiSix_neg_elliptic]
      push_cast
      congr 2
      ring
    _ = _ := by
      let f (x : ℝ) := ellipticCoeffIntegrand τ r (x : ℂ)
      change (∫ x in (0 : ℝ)..1, f (1 - x)) = ∫ x in (0 : ℝ)..1, f x
      rw [intervalIntegral.integral_comp_sub_left f 1, sub_self, sub_zero]

/-- Opposite indices have the same normalized unary theta component. -/
theorem zagierJacobiSixThetaComponent_neg (τ : ℍ) (r : ℤ) :
    zagierJacobiSixThetaComponent τ (-r) = zagierJacobiSixThetaComponent τ r := by
  simp [zagierJacobiSixThetaComponent, zagierJacobiSixEllipticCoeff_neg]

/-- Pairing opposite residues expresses the split scalar as the average of two components. -/
theorem splitJacobiScalar_eq_two (z : ℍ) :
    splitJacobiScalar z = (1 / 2 : ℂ) *
      (zagierJacobiSixThetaComponent (scalePoint 24 (by decide) z) 1 +
        zagierJacobiSixThetaComponent (scalePoint 24 (by decide) z) 5) := by
  have h₁ (τ : ℍ) : zagierJacobiSixThetaComponent τ 11 = zagierJacobiSixThetaComponent τ 1 := by
    rw [show (11 : ℤ) = -1 + 12 * 1 by decide, zagierJacobiSixThetaComponent_shift,
      zagierJacobiSixThetaComponent_neg]
  have h₅ (τ : ℍ) : zagierJacobiSixThetaComponent τ 7 = zagierJacobiSixThetaComponent τ 5 := by
    rw [show (7 : ℤ) = -5 + 12 * 1 by decide, zagierJacobiSixThetaComponent_shift,
      zagierJacobiSixThetaComponent_neg]
  rw [splitJacobiScalar_eq_four, h₁, h₅]
  ring

end NewmanParity
