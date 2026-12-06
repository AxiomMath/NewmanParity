module

public import NewmanParity.ZagierJacobiSix
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.Ring

/-!
# Elliptic Fourier coefficients of Zagier's Jacobi function

The coefficients are actual horizontal period integrals. Cauchy's theorem
and elliptic translation give their relations under changing representatives
modulo twelve, not just formal recurrence relations on a set of symbols.
-/

public section

open Complex UpperHalfPlane
open scoped Real

namespace NewmanParity

private theorem differentiable_jacobiCharacteristic_elliptic (τ : ℍ) (a b : ℂ) :
    Differentiable ℂ (jacobiCharacteristic a b τ) := by
  intro u
  have hθ : DifferentiableAt ℂ (fun w : ℂ ↦ jacobiTheta₂ w (τ : ℂ)) (u + a * τ + b) :=
    differentiableAt_jacobiTheta₂_fst _ τ.coe_im_pos
  have hcomp : DifferentiableAt ℂ (fun w : ℂ ↦ jacobiTheta₂ (w + a * τ + b) (τ : ℂ)) u := by
    change DifferentiableAt ℂ ((fun w : ℂ ↦ jacobiTheta₂ w (τ : ℂ)) ∘
      (fun w : ℂ ↦ w + a * τ + b)) u
    exact hθ.comp u (by fun_prop : DifferentiableAt ℂ (fun w : ℂ ↦ w + a * τ + b) u)
  unfold jacobiCharacteristic
  exact (by fun_prop : DifferentiableAt ℂ (fun w : ℂ ↦ exp (π * I *
    (a ^ 2 * τ + 2 * a * (w + b)))) u).mul hcomp

/-- For a fixed upper-half-plane argument, the elliptic variable is entire. -/
theorem differentiable_zagierJacobiSix_elliptic (τ : ℍ) :
    Differentiable ℂ (zagierJacobiSix τ) := by
  have hA : Differentiable ℂ (jacobiGeneratorA τ) := by
    unfold jacobiGeneratorA
    exact (((differentiable_jacobiCharacteristic_elliptic τ _ _).pow 2).neg).div_const _
  have hB : Differentiable ℂ (jacobiGeneratorB τ) := by
    have h (a b : ℂ) :
        Differentiable ℂ (fun u : ℂ ↦
          (jacobiCharacteristic a b τ u / jacobiCharacteristic a b τ 0) ^ 2) :=
      ((differentiable_jacobiCharacteristic_elliptic τ a b).div_const _).pow 2
    have hg := (((h (1 / 2) 0).add (h 0 0)).add (h 0 (1 / 2))).const_mul (4 : ℂ)
    convert hg using 1
    funext u
    exact jacobiGeneratorB_eq τ u
  unfold zagierJacobiSix zagierJacobiSixNumerator
  fun_prop

private noncomputable def ellipticCoeffIntegrand (τ : ℍ) (r : ℤ) (u : ℂ) : ℂ :=
  exp (-(2 : ℂ) * π * I * (r : ℂ) * u) * zagierJacobiSix τ u

private theorem ellipticCoeffIntegrand_periodic (τ : ℍ) (r : ℤ) :
    Function.Periodic (ellipticCoeffIntegrand τ r) 1 := by
  intro u
  rw [ellipticCoeffIntegrand, ellipticCoeffIntegrand, zagierJacobiSix_periodic_elliptic τ,
    show -(2 : ℂ) * π * I * (r : ℂ) * (u + 1) =
      -(2 : ℂ) * π * I * r * u + ((-r : ℤ) : ℂ) * (2 * π * I) by push_cast; ring,
    exp_add, exp_intCast_mul, exp_two_pi_mul_I, one_zpow, mul_one]

private theorem ellipticCoeffIntegrand_differentiable (τ : ℍ) (r : ℤ) :
    Differentiable ℂ (ellipticCoeffIntegrand τ r) := by
  unfold ellipticCoeffIntegrand
  exact (by fun_prop : Differentiable ℂ (fun u : ℂ ↦ exp (-(2 : ℂ) * π * I * (r : ℂ) * u))).mul
    (differentiable_zagierJacobiSix_elliptic τ)

/-- The `r`th elliptic coefficient as a period integral along the real axis. -/
noncomputable def zagierJacobiSixEllipticCoeff (τ : ℍ) (r : ℤ) : ℂ :=
  ∫ x : ℝ in 0..1, ellipticCoeffIntegrand τ r (x : ℂ)

private theorem periodic_entire_integral_horizontal (f : ℂ → ℂ)
    (hf : Differentiable ℂ f) (hp : Function.Periodic f 1) (y : ℝ) :
    (∫ x : ℝ in 0..1, f ((x : ℂ) + (y : ℂ) * I)) = ∫ x : ℝ in 0..1, f (x : ℂ) := by
  have hc := integral_boundary_rect_eq_zero_of_differentiableOn f 0 (1 + (y : ℂ) * I)
    hf.differentiableOn
  have hcancel (t : ℝ) : f (1 + (t : ℂ) * I) = f ((t : ℂ) * I) := by
    rw [add_comm, hp]
  simp only [zero_re, zero_im, add_re, one_re, mul_re, ofReal_re, Complex.I_re, mul_zero, ofReal_im,
    Complex.I_im, zero_mul, sub_self, add_zero, add_im, one_im, mul_im, mul_one, zero_add,
    ofReal_zero,
    ofReal_one, hcancel, add_sub_cancel_right] at hc
  exact (sub_eq_zero.mp hc).symm

private theorem periodic_entire_integral_translate (f : ℂ → ℂ)
    (hf : Differentiable ℂ f) (hp : Function.Periodic f 1) (v : ℂ) :
    (∫ x : ℝ in 0..1, f ((x : ℂ) + v)) = ∫ x : ℝ in 0..1, f (x : ℂ) := by
  let g : ℝ → ℂ := fun x ↦ f ((x : ℂ) + (v.im : ℂ) * I)
  have hg : Function.Periodic g 1 := by
    intro x
    dsimp only [g]
    rw [ofReal_add, ofReal_one, add_right_comm, hp]
  calc
    _ = ∫ x : ℝ in 0..1, g (x + v.re) := by
      congr 1
      funext x
      dsimp only [g]
      rw [ofReal_add, add_assoc, Complex.re_add_im]
    _ = ∫ x : ℝ in 0..1, g x := by
      rw [intervalIntegral.integral_comp_add_right]
      simpa only [zero_add, add_comm (1 : ℝ)] using hg.intervalIntegral_add_eq v.re 0
    _ = _ := periodic_entire_integral_horizontal _ hf hp _

/-- A horizontal period at any complex offset gives the same coefficient,
up to the factor contributed by the offset in the Fourier monomial. -/
theorem zagierJacobiSixEllipticCoeff_translate (τ : ℍ) (r : ℤ) (v : ℂ) :
    (∫ x : ℝ in 0..1, exp (-(2 : ℂ) * π * I * (r : ℂ) * (x : ℂ)) *
      zagierJacobiSix τ ((x : ℂ) + v)) =
    zagierJacobiSixEllipticCoeff τ r * exp (2 * π * I * (r : ℂ) * v) := by
  have h := periodic_entire_integral_translate (ellipticCoeffIntegrand τ r)
    (ellipticCoeffIntegrand_differentiable τ r) (ellipticCoeffIntegrand_periodic τ r) v
  rw [mul_comm (zagierJacobiSixEllipticCoeff τ r), zagierJacobiSixEllipticCoeff, ← h,
    ← intervalIntegral.integral_const_mul]
  congr 1
  funext x
  rw [ellipticCoeffIntegrand, ← mul_assoc, ← exp_add]
  congr 2
  ring

private theorem ellipticCoeffIntegrand_translate (τ : ℍ) (r k : ℤ) (u : ℂ) :
    ellipticCoeffIntegrand τ r (u + (k : ℂ) * τ) =
      exp (-(2 : ℂ) * π * I * (6 * (k : ℂ) ^ 2 + (r : ℂ) * k) * τ) *
        ellipticCoeffIntegrand τ (r + 12 * k) u := by
  have h := zagierJacobiSix_elliptic τ u k 0
  simp only [Int.cast_zero, add_zero] at h
  rw [ellipticCoeffIntegrand, ellipticCoeffIntegrand, h, ← mul_assoc, ← mul_assoc, ← exp_add,
    ← exp_add]
  congr 2
  push_cast
  ring

/-- Translation by `k τ` in the elliptic variable relates the actual coefficients at
`r` and `r + 12 k`. -/
theorem zagierJacobiSixEllipticCoeff_shift (τ : ℍ) (r k : ℤ) :
    zagierJacobiSixEllipticCoeff τ (r + 12 * k) =
      exp (2 * π * I * (6 * (k : ℂ) ^ 2 + (r : ℂ) * k) * τ) *
        zagierJacobiSixEllipticCoeff τ r := by
  have h := periodic_entire_integral_translate (ellipticCoeffIntegrand τ r)
    (ellipticCoeffIntegrand_differentiable τ r) (ellipticCoeffIntegrand_periodic τ r) ((k : ℂ) * τ)
  simp_rw [ellipticCoeffIntegrand_translate] at h
  rw [intervalIntegral.integral_const_mul] at h
  let E : ℂ := 2 * π * I * (6 * (k : ℂ) ^ 2 + (r : ℂ) * k) * τ
  have hE : -(2 : ℂ) * π * I * (6 * (k : ℂ) ^ 2 + (r : ℂ) * k) * τ = -E := by
    dsimp only [E]
    ring
  rw [hE] at h
  change exp (-E) * zagierJacobiSixEllipticCoeff τ (r + 12 * k) =
    zagierJacobiSixEllipticCoeff τ r at h
  change zagierJacobiSixEllipticCoeff τ (r + 12 * k) = exp E * zagierJacobiSixEllipticCoeff τ r
  rw [← h, ← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]

/-- The theta coefficient with the Gaussian `exp(2πi r²τ/24)` removed. -/
@[expose] noncomputable def zagierJacobiSixThetaComponent (τ : ℍ) (r : ℤ) : ℂ :=
  exp (-(2 : ℂ) * π * I * (r : ℂ) ^ 2 * τ / 24) * zagierJacobiSixEllipticCoeff τ r

/-- The theta component depends only on its elliptic index modulo twelve. -/
theorem zagierJacobiSixThetaComponent_shift (τ : ℍ) (r k : ℤ) :
    zagierJacobiSixThetaComponent τ (r + 12 * k) = zagierJacobiSixThetaComponent τ r := by
  rw [zagierJacobiSixThetaComponent, zagierJacobiSixThetaComponent,
    zagierJacobiSixEllipticCoeff_shift, ← mul_assoc, ← exp_add]
  congr 2
  push_cast
  ring

end NewmanParity
