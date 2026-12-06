module

public import NewmanParity.JacobiModular
public import NewmanParity.LZJacobiNormalization
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Zagier's explicit weight-two, index-six Jacobi function

We use Zagier's polynomial in the actual two-variable theta ratios and the
normalized level-one Eisenstein series. The transformation laws are proved
here independently of any assertion about CM traces.
-/

public section

open Complex UpperHalfPlane ModularForm ModularGroup
open scoped MatrixGroups Real

namespace NewmanParity

/-- The explicit Jacobi function `φ⁽⁶⁾` in Zagier's trace formula. -/
@[expose] noncomputable def zagierJacobiSix (τ : ℍ) (u : ℂ) : ℂ :=
  zagierJacobiSixNumerator (jacobiGeneratorA τ u) (jacobiGeneratorB τ u) (E₄ τ) (E₆ τ) /
    12 ^ (5 : ℕ)

private theorem zagierJacobiSixNumerator_scale (j e a b e4 e6 : ℂ) (hj : j ≠ 0) :
    zagierJacobiSixNumerator (j ^ (-2 : ℤ) * e * a) (e * b) (j ^ 4 * e4) (j ^ 6 * e6) =
      j ^ 2 * e ^ 6 * zagierJacobiSixNumerator a b e4 e6 := by
  simp only [zagierJacobiSixNumerator, zpow_neg, zpow_ofNat]
  field_simp

private theorem levelOne_transform {k : ℤ} (f : ModularForm 𝒮ℒ k) (γ : SL(2, ℤ)) (τ : ℍ) :
    f (γ • τ) = denom γ τ ^ k * f τ := by
  exact SlashInvariantForm.slash_action_eqn'' f (Set.mem_range_self γ) τ

/-- The actual `φ⁽⁶⁾` satisfies the weight `2`, index `6` modular transformation. -/
theorem zagierJacobiSix_transform (γ : SL(2, ℤ)) (τ : ℍ) (u : ℂ) :
    zagierJacobiSix (γ • τ) (u / denom γ τ) =
      denom γ τ ^ 2 * exp (12 * π * I * (γ 1 0 : ℂ) * u ^ 2 / denom γ τ) *
        zagierJacobiSix τ u := by
  simp only [zagierJacobiSix, jacobiGeneratorA_transform, jacobiGeneratorB_transform,
    levelOne_transform E₄, levelOne_transform E₆, zpow_ofNat]
  rw [zagierJacobiSixNumerator_scale _ _ _ _ _ _ (denom_ne_zero γ τ), ← exp_natCast_mul]
  push_cast
  rw [show 6 * (2 * (π * I * (γ 1 0 : ℂ) * u ^ 2 / denom γ τ)) =
    12 * π * I * (γ 1 0 : ℂ) * u ^ 2 / denom γ τ by ring, mul_div_assoc]

private theorem zagierJacobiSixNumerator_scale_elliptic (e a b e4 e6 : ℂ) :
    zagierJacobiSixNumerator (e * a) (e * b) e4 e6 =
      e ^ 6 * zagierJacobiSixNumerator a b e4 e6 := by
  simpa only [one_zpow, one_mul, one_pow] using
    zagierJacobiSixNumerator_scale 1 e a b e4 e6 one_ne_zero

/-- The actual `φ⁽⁶⁾` satisfies the elliptic transformation of index six. -/
theorem zagierJacobiSix_elliptic (τ : ℍ) (u : ℂ) (k l : ℤ) :
    zagierJacobiSix τ (u + (k : ℂ) * τ + (l : ℂ)) =
      exp (-(12 : ℂ) * π * I * ((k : ℂ) ^ 2 * τ + 2 * (k : ℂ) * u)) * zagierJacobiSix τ u := by
  simp only [zagierJacobiSix, jacobiGeneratorA_elliptic, jacobiGeneratorB_elliptic,
    zagierJacobiSixNumerator_scale_elliptic, ← exp_natCast_mul]
  push_cast
  rw [show 6 * (-(2 : ℂ) * π * I * ((k : ℂ) ^ 2 * τ + 2 * (k : ℂ) * u)) =
    -(12 : ℂ) * π * I * ((k : ℂ) ^ 2 * τ + 2 * (k : ℂ) * u) by ring, mul_div_assoc]

/-- The elliptic argument has period one. -/
theorem zagierJacobiSix_periodic_elliptic (τ : ℍ) : Function.Periodic (zagierJacobiSix τ) 1 := by
  intro u
  simpa using zagierJacobiSix_elliptic τ u 0 1

/-- The modular argument has period one, in the upper half-plane. -/
theorem zagierJacobiSix_translate (τ : ℍ) (u : ℂ) :
    zagierJacobiSix (T • τ) u = zagierJacobiSix τ u := by
  have h : denom T τ = 1 := by simp [ModularGroup.denom_apply]
  simpa [h] using zagierJacobiSix_transform T τ u

end NewmanParity
