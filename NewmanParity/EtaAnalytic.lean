module

public import Mathlib.NumberTheory.ModularForms.DedekindEta
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Analytic eta coordinates

The level-six trace uses the eta quotient on the upper half-plane, rather
than a function defined by formal substitution. These are its normalizations.
-/

public section

open UpperHalfPlane

namespace NewmanParity

/-- The level-three coordinate on the upper half-plane. -/
@[expose] noncomputable def levelThreeAnalyticT (z : ℍ) : ℂ :=
  (ModularForm.eta (z : ℂ) / ModularForm.eta (3 * (z : ℂ))) ^ 12

/-- The level-six eta quotient on the upper half-plane. -/
@[expose] noncomputable def levelSixAnalyticU (z : ℍ) : ℂ :=
  (ModularForm.eta (z : ℂ) * ModularForm.eta (2 * (z : ℂ)) /
    (ModularForm.eta (3 * (z : ℂ)) * ModularForm.eta (6 * (z : ℂ)))) ^ 4

/-- The Hauptmodul used in the level-six trace. -/
@[expose] noncomputable def levelSixAnalyticJ (z : ℍ) : ℂ :=
  levelSixAnalyticU z + 4 + 81 / levelSixAnalyticU z

private theorem eta_pos_scale_ne_zero (z : ℍ) (r : ℝ) (hr : 0 < r) :
    ModularForm.eta ((r : ℂ) * (z : ℂ)) ≠ 0 := by
  apply ModularForm.eta_ne_zero
  change 0 < (((r : ℂ) * (z : ℂ))).im
  simpa [Complex.mul_im] using mul_pos hr z.coe_im_pos

/-- The actual eta quotient does not vanish on the upper half-plane. -/
theorem levelSixAnalyticU_ne_zero (z : ℍ) : levelSixAnalyticU z ≠ 0 := by
  have h₁ : ModularForm.eta (z : ℂ) ≠ 0 := ModularForm.eta_ne_zero z.coe_im_pos
  have h₂ : ModularForm.eta (2 * (z : ℂ)) ≠ 0 := by
    simpa using eta_pos_scale_ne_zero z 2 (by norm_num)
  have h₃ : ModularForm.eta (3 * (z : ℂ)) ≠ 0 := by
    simpa using eta_pos_scale_ne_zero z 3 (by norm_num)
  have h₆ : ModularForm.eta (6 * (z : ℂ)) ≠ 0 := by
    simpa using eta_pos_scale_ne_zero z 6 (by norm_num)
  exact pow_ne_zero _ (div_ne_zero (mul_ne_zero h₁ h₂) (mul_ne_zero h₃ h₆))

/-- The product of the two level-three eta coordinates is `U³`. -/
theorem levelThreeAnalyticT_mul_double (z : ℍ) :
    levelThreeAnalyticT z *
        (ModularForm.eta (2 * (z : ℂ)) / ModularForm.eta (6 * (z : ℂ))) ^ 12 =
      levelSixAnalyticU z ^ 3 := by
  rw [levelThreeAnalyticT, levelSixAnalyticU, ← pow_mul, ← mul_pow, div_mul_div_comm]


/-- The analytic product part of eta, expressed in the cusp variable. -/
@[expose] noncomputable def etaProductAnalytic (q : ℂ) : ℂ := ∏' n : ℕ, (1 - q ^ (n + 1))

private theorem qParam_nat_mul (k : ℕ) (z : ℂ) :
    Function.Periodic.qParam 1 ((k : ℂ) * z) = (Function.Periodic.qParam 1 z) ^ k := by
  simp only [Function.Periodic.qParam, ← Complex.exp_natCast_mul]
  congr 1
  ring

/-- The analytic eta ratio in the cusp variable after the substitution `q ↦ q^k`. -/
@[expose] noncomputable def etaRatioAnalytic (k : ℕ) (q : ℂ) : ℂ :=
  etaProductAnalytic (q ^ k) / etaProductAnalytic (q ^ (3 * k))

/-- The exponent of the pole scales with the rescaling of the argument. -/
theorem qParam_pow_mul_etaRatioAnalytic (k : ℕ) (z : ℍ) :
    let q := Function.Periodic.qParam 1 (z : ℂ)
    q ^ k * (ModularForm.eta ((k : ℂ) * (z : ℂ)) /
      ModularForm.eta (((3 * k : ℕ) : ℂ) * (z : ℂ))) ^ 12 = etaRatioAnalytic k q ^ 12 := by
  dsimp only
  let q := Function.Periodic.qParam 1 (z : ℂ)
  let a (j : ℕ) := Function.Periodic.qParam 24 ((j : ℂ) * (z : ℂ))
  have heta (j : ℕ) : ModularForm.eta ((j : ℂ) * (z : ℂ)) = a j * etaProductAnalytic (q ^ j) := by
    unfold ModularForm.eta ModularForm.eta_q etaProductAnalytic
    rw [show Function.Periodic.qParam 1 ((j : ℂ) * (z : ℂ)) = q ^ j from qParam_nat_mul j z]
  have hmono : q ^ k * (a k / a (3 * k)) ^ 12 = 1 := by
    dsimp only [a, q, Function.Periodic.qParam]
    simp only [← Complex.exp_add, ← Complex.exp_sub, ← Complex.exp_natCast_mul]
    convert Complex.exp_zero using 1
    push_cast
    ring_nf
  change q ^ k * (ModularForm.eta ((k : ℂ) * (z : ℂ)) /
    ModularForm.eta (((3 * k : ℕ) : ℂ) * (z : ℂ))) ^ 12 = _
  rw [heta, heta, etaRatioAnalytic, mul_div_mul_comm, mul_pow, ← mul_assoc, hmono, one_mul]

/-- Removing the simple pole of the level-three coordinate leaves the twelfth
power of the corresponding analytic Euler product ratio. -/
theorem qParam_mul_levelThreeAnalyticT (z : ℍ) :
    let q := Function.Periodic.qParam 1 (z : ℂ)
    q * levelThreeAnalyticT z = etaRatioAnalytic 1 q ^ 12 := by
  simpa [levelThreeAnalyticT] using qParam_pow_mul_etaRatioAnalytic 1 z

/-- The level-three coordinate at twice the argument has a double pole. -/
theorem qParam_sq_mul_doubleLevelThreeAnalyticT (z : ℍ) :
    let q := Function.Periodic.qParam 1 (z : ℂ)
    q ^ 2 * (ModularForm.eta (2 * (z : ℂ)) / ModularForm.eta (6 * (z : ℂ))) ^ 12 =
      etaRatioAnalytic 2 q ^ 12 := by
  simpa using qParam_pow_mul_etaRatioAnalytic 2 z

/-- The analytic quotient with its monomial prefactor removed. -/
@[expose] noncomputable def levelSixRegularAnalyticU (q : ℂ) : ℂ :=
  (etaProductAnalytic q * etaProductAnalytic (q ^ 2) /
    (etaProductAnalytic (q ^ 3) * etaProductAnalytic (q ^ 6))) ^ 4

/-- Removing the simple pole of the level-six eta quotient leaves the product
ratio in the cusp variable with no fractional powers. -/
theorem qParam_mul_levelSixAnalyticU (z : ℍ) :
    let q := Function.Periodic.qParam 1 (z : ℂ)
    q * levelSixAnalyticU z = levelSixRegularAnalyticU q := by
  let q := Function.Periodic.qParam 1 (z : ℂ)
  let a (k : ℕ) := Function.Periodic.qParam 24 ((k : ℂ) * (z : ℂ))
  have heta (k : ℕ) : ModularForm.eta ((k : ℂ) * (z : ℂ)) = a k * etaProductAnalytic (q ^ k) := by
    unfold ModularForm.eta ModularForm.eta_q etaProductAnalytic
    rw [show Function.Periodic.qParam 1 ((k : ℂ) * (z : ℂ)) = q ^ k from qParam_nat_mul k z]
  have hmono : q * (a 1 * a 2 / (a 3 * a 6)) ^ 4 = 1 := by
    dsimp only [a, q, Function.Periodic.qParam]
    simp only [← Complex.exp_add, ← Complex.exp_sub, ← Complex.exp_natCast_mul]
    convert Complex.exp_zero using 1
    push_cast
    ring_nf
  have h1 := heta 1
  norm_num only [Nat.cast_one, one_mul, pow_one] at h1
  have h2 := heta 2
  have h3 := heta 3
  have h6 := heta 6
  push_cast at h2 h3 h6
  change q * levelSixAnalyticU z = levelSixRegularAnalyticU q
  rw [levelSixAnalyticU, levelSixRegularAnalyticU, h1, h2, h3, h6]
  rw [mul_mul_mul_comm (a 1), mul_mul_mul_comm (a 3), mul_div_mul_comm, mul_pow,
    ← mul_assoc, hmono, one_mul]

/-- A formula for `q J` in the cusp variable, with the entire polar part
coming from the monomial prefactor of `U`. -/
theorem qParam_mul_levelSixAnalyticJ (z : ℍ) :
    let q := Function.Periodic.qParam 1 (z : ℂ)
    let A := levelSixRegularAnalyticU q
    q * levelSixAnalyticJ z = A + 4 * q + 81 * q ^ 2 / A := by
  dsimp only
  rw [← qParam_mul_levelSixAnalyticU z, levelSixAnalyticJ]
  have hU := levelSixAnalyticU_ne_zero z
  have hq := Function.Periodic.qParam_ne_zero (h := 1) (z := (z : ℂ))
  field_simp

end NewmanParity
