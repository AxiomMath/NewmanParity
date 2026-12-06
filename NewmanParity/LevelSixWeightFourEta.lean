module

public import NewmanParity.EtaSquareMultiplier
import all NewmanParity.EtaSquareMultiplier
import all NewmanParity.EtaMultiplier
import all NewmanParity.EtaAnalytic
import all NewmanParity.EtaTaylor
import all NewmanParity.EtaCusps
import Mathlib.Tactic.Ring

/-!
# The nonvanishing weight-four level-six eta product

The product of the four eta squares at scales `1, 2, 3, 6` has weight four
and trivial multiplier at the integral and Atkin–Lehner generators. Its
simple zero at the standard cusp is seen directly from the Euler product.
-/

public section

open Complex UpperHalfPlane ModularForm ModularGroup
open scoped MatrixGroups Real Manifold

namespace NewmanParity

/-- The weight-four eta product on the actual upper half-plane. -/
noncomputable def levelSixWeightFourEta (z : ℍ) : ℂ :=
  η z ^ 2 * η (2 * (z : ℂ)) ^ 2 * η (3 * (z : ℂ)) ^ 2 * η (6 * (z : ℂ)) ^ 2

/-- The eta product has no zero in the upper half-plane. -/
theorem levelSixWeightFourEta_ne_zero (z : ℍ) : levelSixWeightFourEta z ≠ 0 := by
  unfold levelSixWeightFourEta
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (eta_ne_zero z.coe_im_pos))
    (pow_ne_zero _ (by simpa using eta_pos_scale_ne_zero z 2 (by norm_num))))
    (pow_ne_zero _ (by simpa using eta_pos_scale_ne_zero z 3 (by norm_num))))
    (pow_ne_zero _ (by simpa using eta_pos_scale_ne_zero z 6 (by norm_num)))

private theorem etaSquareMultiplier_four_product (a b c d : SL(2, ℤ))
    (h₄ : etaQuarter a + etaQuarter b + etaQuarter c + etaQuarter d = 0)
    (h₃ : etaCube a + etaCube b + etaCube c + etaCube d = 0) :
    etaSquareMultiplier a * etaSquareMultiplier b * etaSquareMultiplier c *
      etaSquareMultiplier d = 1 := by
  calc
    _ = (-I : ℂ) ^ (etaQuarter a + etaQuarter b + etaQuarter c + etaQuarter d).val *
        (etaCubeRoot ^ 2) ^ (etaCube a + etaCube b + etaCube c + etaCube d).val := by
      simp only [etaSquareMultiplier, pow_val_add_of_pow_eq_one _ neg_I_pow_four,
        pow_val_add_of_pow_eq_one _ etaSquareCubeRoot_pow_three]
      ac_rfl
    _ = 1 := by simp [h₄, h₃]

private theorem etaQuarterExponent_levelSix : ∀ a b k d : ZMod 4, a * d - b * (6 * k) = 1 →
    etaQuarterExponent a b (6 * k) d + etaQuarterExponent a (2 * b) (3 * k) d +
      etaQuarterExponent a (3 * b) (2 * k) d + etaQuarterExponent a (6 * b) k d = 0 := by decide

private theorem eta_square_scaled_transform (γ : SL(2, ℤ)) (n : ℕ) (hn : 0 < n) (k : ℤ)
    (hk : (n : ℤ) * k = γ 1 0) (z : ℍ) :
    η ((n : ℂ) * (γ • z : ℍ)) ^ 2 =
      etaSquareMultiplier (rescaledMatrix γ n k hk) * denom γ z * η ((n : ℂ) * z) ^ 2 := by
  have h := eta_square_transform (rescaledMatrix γ n k hk) (scalePoint n hn z)
  rw [rescaledMatrix_denom] at h
  simpa only [rescaledMatrix_smul, coe_scalePoint] using h

/-- The eta product is holomorphic throughout the upper half-plane. -/
theorem mdifferentiable_levelSixWeightFourEta : MDiff levelSixWeightFourEta := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  let F (z : ℂ) := η z ^ 2 * η (2 * z) ^ 2 * η (3 * z) ^ 2 * η (6 * z) ^ 2
  apply DifferentiableOn.congr (f := F)
  · intro z hz
    have h₁ := differentiableAt_eta_of_mem_upperHalfPlaneSet hz
    have h₂ : DifferentiableAt ℂ (fun w : ℂ ↦ η (2 * w)) z := by
      simpa only [ofReal_ofNat] using eta_mul_differentiable hz (by norm_num : (0 : ℝ) < 2)
    have h₃ : DifferentiableAt ℂ (fun w : ℂ ↦ η (3 * w)) z := by
      simpa only [ofReal_ofNat] using eta_mul_differentiable hz (by norm_num : (0 : ℝ) < 3)
    have h₆ : DifferentiableAt ℂ (fun w : ℂ ↦ η (6 * w)) z := by
      simpa only [ofReal_ofNat] using eta_mul_differentiable hz (by norm_num : (0 : ℝ) < 6)
    exact ((((h₁.pow 2).mul (h₂.pow 2)).mul (h₃.pow 2)).mul (h₆.pow 2)).differentiableWithinAt
  · intro z hz
    simp only [Function.comp_apply, levelSixWeightFourEta, ofComplex_apply_of_im_pos hz, F]

/-- Integral level-six transformation, with the usual weight-four factor. -/
theorem levelSixWeightFourEta_smul (γ : SL(2, ℤ)) (hγ : (6 : ℤ) ∣ γ 1 0) (z : ℍ) :
    levelSixWeightFourEta (γ • z) = denom γ z ^ 4 * levelSixWeightFourEta z := by
  obtain ⟨k, hk⟩ := hγ
  have h2 : (2 : ℤ) * (3 * k) = γ 1 0 := by rw [hk]; ring
  have h3 : (3 : ℤ) * (2 * k) = γ 1 0 := by rw [hk]; ring
  have h6 : (6 : ℤ) * k = γ 1 0 := hk.symm
  let g₂ := rescaledMatrix γ 2 (3 * k) h2
  let g₃ := rescaledMatrix γ 3 (2 * k) h3
  let g₆ := rescaledMatrix γ 6 k h6
  have h₄ : etaQuarter γ + etaQuarter g₂ + etaQuarter g₃ + etaQuarter g₆ = 0 := by
    have hD := det_residue 4 γ
    rw [hk, Int.cast_mul, Int.cast_ofNat] at hD
    have hh := etaQuarterExponent_levelSix _ _ _ _ hD
    simpa [etaQuarter, g₂, g₃, g₆, rescaledMatrix, hk] using hh
  have hC₂ : etaCube g₂ = -etaCube γ := by
    have h := etaCube_rescaledMatrix_neg γ h2 (by simp : (1 : ℤ) * γ 1 0 = γ 1 0)
      (by decide) (by simp [hk, show (3 : ZMod 3) = 0 by decide,
        show (6 : ZMod 3) = 0 by decide])
    simpa only [rescaledMatrix_one, g₂] using h
  have hC₆ : etaCube g₆ = -etaCube g₃ := by
    apply etaCube_rescaledMatrix_neg γ h6 h3 (by decide)
    push_cast
    rw [← mul_assoc, show (2 : ZMod 3) * 2 = 1 by decide, one_mul]
  have h₃ : etaCube γ + etaCube g₂ + etaCube g₃ + etaCube g₆ = 0 := by simp [hC₂, hC₆]
  have hm := etaSquareMultiplier_four_product γ g₂ g₃ g₆ h₄ h₃
  have he₂ := eta_square_scaled_transform γ 2 (by decide) (3 * k) h2 z
  have he₃ := eta_square_scaled_transform γ 3 (by decide) (2 * k) h3 z
  have he₆ := eta_square_scaled_transform γ 6 (by decide) k h6 z
  simp only [Nat.cast_ofNat] at he₂ he₃ he₆
  dsimp only [g₂, g₃, g₆] at hm
  simp only [levelSixWeightFourEta, eta_square_transform, he₂, he₃, he₆]
  rw [← one_mul (denom γ z ^ 4 * _), ← hm]
  ring

private theorem eta_square_atkinTwo (i : Fin 4) (z : ℍ) :
    η ((etaScale i : ℂ) * (levelSixAtkinLehnerTwo z : ℂ)) ^ 2 =
      etaSquareMultiplier (atkinTwoMatrix i) * (atkinTwoDenomFactor i * (3 * (z : ℂ) - 1)) *
        η ((atkinTwoScale i : ℂ) * (z : ℂ)) ^ 2 := by
  rw [← atkinTwo_argument, eta_square_transform, atkinTwo_denom, coe_scalePoint]

private theorem eta_square_atkinThree (i : Fin 4) (z : ℍ) :
    η ((etaScale i : ℂ) * (levelSixAtkinLehnerThree z : ℂ)) ^ 2 =
      etaSquareMultiplier (atkinThreeMatrix i) * (atkinThreeDenomFactor i * (2 * (z : ℂ) - 1)) *
        η ((atkinThreeScale i : ℂ) * (z : ℂ)) ^ 2 := by
  rw [← atkinThree_argument, eta_square_transform, atkinThree_denom, coe_scalePoint]

/-- The weight-four law for the actual degree-two Atkin–Lehner map. -/
theorem levelSixWeightFourEta_atkinLehnerTwo (z : ℍ) :
    levelSixWeightFourEta (levelSixAtkinLehnerTwo z) = 4 * (3 * (z : ℂ) - 1) ^ 4 *
      levelSixWeightFourEta z := by
  have hm := etaSquareMultiplier_four_product (atkinTwoMatrix 0) (atkinTwoMatrix 1)
    (atkinTwoMatrix 2) (atkinTwoMatrix 3) (by decide) (by decide)
  have h₀ := eta_square_atkinTwo 0 z
  have h₁ := eta_square_atkinTwo 1 z
  have h₂ := eta_square_atkinTwo 2 z
  have h₃ := eta_square_atkinTwo 3 z
  norm_num [etaScale, atkinTwoScale, atkinTwoDenomFactor] at h₀ h₁ h₂ h₃
  rw [levelSixWeightFourEta]
  simp only [coe_levelSixAtkinLehnerTwo]
  rw [h₀, h₁, h₂, h₃, ← one_mul (4 * _), ← hm, levelSixWeightFourEta]
  ring

/-- The weight-four law for the actual degree-three Atkin–Lehner map. -/
theorem levelSixWeightFourEta_atkinLehnerThree (z : ℍ) :
    levelSixWeightFourEta (levelSixAtkinLehnerThree z) = 9 * (2 * (z : ℂ) - 1) ^ 4 *
      levelSixWeightFourEta z := by
  have hm := etaSquareMultiplier_four_product (atkinThreeMatrix 0) (atkinThreeMatrix 1)
    (atkinThreeMatrix 2) (atkinThreeMatrix 3) (by decide) (by decide)
  have h₀ := eta_square_atkinThree 0 z
  have h₁ := eta_square_atkinThree 1 z
  have h₂ := eta_square_atkinThree 2 z
  have h₃ := eta_square_atkinThree 3 z
  norm_num [etaScale, atkinThreeScale, atkinThreeDenomFactor] at h₀ h₁ h₂ h₃
  rw [levelSixWeightFourEta]
  simp only [coe_levelSixAtkinLehnerThree]
  rw [h₀, h₁, h₂, h₃, ← one_mul (9 * _), ← hm, levelSixWeightFourEta]
  ring

/-- The Euler product of the four eta squares, with its leading monomial removed. -/
noncomputable def levelSixWeightFourEtaProduct (q : ℂ) : ℂ :=
  etaProductAnalytic q ^ 2 * etaProductAnalytic (q ^ 2) ^ 2 *
    etaProductAnalytic (q ^ 3) ^ 2 * etaProductAnalytic (q ^ 6) ^ 2

/-- The actual eta product has the normalized cusp representation `q P(q)`. -/
theorem levelSixWeightFourEta_eq_qParam (z : ℍ) :
    let q := Function.Periodic.qParam 1 (z : ℂ)
    levelSixWeightFourEta z = q * levelSixWeightFourEtaProduct q := by
  dsimp only
  let q := Function.Periodic.qParam 1 (z : ℂ)
  let a (j : ℕ) := Function.Periodic.qParam 24 ((j : ℂ) * (z : ℂ))
  have heta (j : ℕ) : η ((j : ℂ) * (z : ℂ)) = a j * etaProductAnalytic (q ^ j) := by
    unfold ModularForm.eta ModularForm.eta_q etaProductAnalytic
    rw [qParam_nat_mul]
  have hm : a 1 ^ 2 * a 2 ^ 2 * a 3 ^ 2 * a 6 ^ 2 = q := by
    dsimp only [a, q, Function.Periodic.qParam]
    simp only [← exp_natCast_mul, ← exp_add]
    congr 1
    push_cast
    ring
  have h₁ : η z = a 1 * etaProductAnalytic q := by simpa using heta 1
  have h₂ := heta 2
  have h₃ := heta 3
  have h₆ := heta 6
  simp only [Nat.cast_ofNat] at h₂ h₃ h₆
  simp only [levelSixWeightFourEta, levelSixWeightFourEtaProduct, h₁, h₂, h₃, h₆, mul_pow]
  calc
    _ = (a 1 ^ 2 * a 2 ^ 2 * a 3 ^ 2 * a 6 ^ 2) *
        (etaProductAnalytic q ^ 2 * etaProductAnalytic (q ^ 2) ^ 2 *
          etaProductAnalytic (q ^ 3) ^ 2 * etaProductAnalytic (q ^ 6) ^ 2) := by ring
    _ = _ := by rw [hm]

/-- The regular factor of the normalized weight-four cusp germ is analytic. -/
theorem analyticAt_levelSixWeightFourEtaProduct : AnalyticAt ℂ levelSixWeightFourEtaProduct 0 := by
  have h₁ := analyticAt_etaProductAnalytic_pow 1 one_ne_zero
  simp only [pow_one] at h₁
  have h₂ := analyticAt_etaProductAnalytic_pow 2 (by decide)
  have h₃ := analyticAt_etaProductAnalytic_pow 3 (by decide)
  have h₆ := analyticAt_etaProductAnalytic_pow 6 (by decide)
  exact (((h₁.fun_pow 2).fun_mul (h₂.fun_pow 2)).fun_mul (h₃.fun_pow 2)).fun_mul (h₆.fun_pow 2)

/-- The normalized leading cusp coefficient is one. -/
@[simp] theorem levelSixWeightFourEtaProduct_zero : levelSixWeightFourEtaProduct 0 = 1 := by
  simp [levelSixWeightFourEtaProduct, etaProductAnalytic_zero]

end NewmanParity
