module

public import NewmanParity.JacobiThetaDecomposition
public import NewmanParity.EtaMultiplier
import Mathlib.Tactic.Ring

/-! Elliptic translations of the actual unary index-six theta sums. -/

public section

open Complex UpperHalfPlane
open scoped Real BigOperators

namespace NewmanParity

/-- The residue theta sum with an arbitrary integral representative. -/
@[expose] noncomputable def jacobiThetaSixAt (τ : ℍ) (u : ℂ) (r : ℤ) : ℂ :=
  ∑' k : ℤ, jacobiTheta₂_term (r + 12 * k) u ((τ : ℂ) / 12)

theorem jacobiThetaSixAt_fin (τ : ℍ) (u : ℂ) (r : Fin 12) :
    jacobiThetaSixAt τ u (r.val : ℤ) = jacobiThetaSix τ u r := rfl

/-- The theta sum depends only on the residue class of the representative. -/
theorem jacobiThetaSixAt_shift (τ : ℍ) (u : ℂ) (r l : ℤ) :
    jacobiThetaSixAt τ u (r + 12 * l) = jacobiThetaSixAt τ u r := by
  simp only [jacobiThetaSixAt]
  conv_rhs => rw [← (Equiv.addLeft l).tsum_eq]
  refine tsum_congr fun k ↦ ?_
  congr 1
  change r + 12 * l + 12 * k = r + 12 * (l + k)
  ring

/-- The theta sum for a residue can be read from a single translated zero sum. -/
theorem jacobiThetaSixAt_from_zero (τ : ℍ) (u : ℂ) (r : ℤ) :
    jacobiThetaSixAt τ u r =
      exp (2 * π * I * ((r : ℂ) ^ 2 * τ / 24 + (r : ℂ) * u)) *
        jacobiThetaSixAt τ (u + (r : ℂ) * τ / 12) 0 := by
  simp only [jacobiThetaSixAt, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  simp only [jacobiTheta₂_term, ← exp_add]
  push_cast
  congr 1
  ring

/-- An elliptic shift by `x/12` acts by the additive character of the residue. -/
theorem jacobiThetaSixAt_translate_fraction (τ : ℍ) (u : ℂ) (r x : ℤ) :
    jacobiThetaSixAt τ (u + (x : ℂ) / 12) r =
      exp (2 * π * I * (r : ℂ) * (x : ℂ) / 12) * jacobiThetaSixAt τ u r := by
  simp only [jacobiThetaSixAt, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  simp only [jacobiTheta₂_term, ← exp_add]
  have hE :
      2 * π * I * ((r + 12 * k : ℤ) : ℂ) * (u + (x : ℂ) / 12) +
        π * I * ((r + 12 * k : ℤ) : ℂ) ^ 2 * ((τ : ℂ) / 12) =
      (2 * π * I * (r : ℂ) * (x : ℂ) / 12 +
        (2 * π * I * ((r + 12 * k : ℤ) : ℂ) * u +
          π * I * ((r + 12 * k : ℤ) : ℂ) ^ 2 * ((τ : ℂ) / 12))) +
        ((k * x : ℤ) : ℂ) * (2 * π * I) := by
    push_cast
    ring
  rw [hE, exp_add, exp_intCast_mul, exp_two_pi_mul_I, one_zpow, mul_one]

/-- The full imaginary lattice shift preserves the residue and contributes
the ordinary elliptic factor of index six. -/
theorem jacobiThetaSixAt_translate_vertical (τ : ℍ) (u : ℂ) (r l : ℤ) :
    jacobiThetaSixAt τ (u + (l : ℂ) * τ) r =
      exp (-(12 : ℂ) * π * I * ((l : ℂ) ^ 2 * τ + 2 * (l : ℂ) * u)) *
        jacobiThetaSixAt τ u r := by
  simp only [jacobiThetaSixAt, ← tsum_mul_left]
  conv_rhs => rw [← (Equiv.addRight l).tsum_eq]
  refine tsum_congr fun k ↦ ?_
  change jacobiTheta₂_term (r + 12 * k) (u + (l : ℂ) * τ) ((τ : ℂ) / 12) =
    exp (-(12 : ℂ) * π * I * ((l : ℂ) ^ 2 * τ + 2 * (l : ℂ) * u)) *
      jacobiTheta₂_term (r + 12 * (k + l)) u ((τ : ℂ) / 12)
  simp only [jacobiTheta₂_term, ← exp_add]
  push_cast
  congr 1
  ring

/-- The zero component at elliptic argument zero is the classical theta
series evaluated at six times the modular argument. -/
theorem jacobiThetaSixAt_zero_eq_classical (τ : ℍ) :
    jacobiThetaSixAt τ 0 0 = classicalTheta (scalePoint 6 (by decide) τ) := by
  rw [jacobiThetaSixAt, classicalTheta, jacobiTheta]
  refine tsum_congr fun k ↦ ?_
  simp only [zero_add, coe_scalePoint, jacobiTheta₂_term]
  push_cast
  congr 1
  ring

end NewmanParity
