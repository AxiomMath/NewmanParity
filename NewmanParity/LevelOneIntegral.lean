module

public import NewmanParity.EtaTaylor
public import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula

/-!
# Integral expansions of `E₄` and `Δ`

The width-one expansions of the level-one generators have integral coefficients.
We use the normalized divisor sum for `E₄` and the eta product for `Δ`.
-/

public section

namespace NewmanParity

open Filter UpperHalfPlane EisensteinSeries
open scoped Topology ArithmeticFunction.sigma

/-- The integral expansion of the normalized Eisenstein series of weight four. -/
@[expose] noncomputable def E4SeriesInt : PowerSeries ℤ :=
  PowerSeries.mk fun n ↦ if n = 0 then 1 else 240 * (σ 3 n : ℤ)

/-- The integral series maps to the actual width-one expansion of `E₄`. -/
theorem map_E4SeriesInt_complex :
    PowerSeries.map (Int.castRingHom ℂ) E4SeriesInt = qExpansion 1 ModularForm.E₄ := by
  ext n
  have h := E_qExpansion_coeff (k := 4) (by decide) ⟨2, rfl⟩ n
  change (qExpansion 1 ModularForm.E₄).coeff n = _ at h
  rw [PowerSeries.coeff_map, E4SeriesInt, PowerSeries.coeff_mk, h]
  split_ifs <;>
    norm_num [show bernoulli 4 = -1 / 30 by decide +kernel]

/-- The normalized Eisenstein series of weight four reduces to one modulo two. -/
@[simp] theorem map_E4SeriesInt_modTwo :
    PowerSeries.map (Int.castRingHom (ZMod 2)) E4SeriesInt = 1 := by
  ext n
  rw [PowerSeries.coeff_map, E4SeriesInt, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  split_ifs
  · simp
  · rw [map_mul, show (Int.castRingHom (ZMod 2)) 240 = 0 by decide, zero_mul]

/-- The integral expansion of the normalized Eisenstein series of weight six. -/
@[expose] noncomputable def E6SeriesInt : PowerSeries ℤ :=
  PowerSeries.mk fun n ↦ if n = 0 then 1 else -504 * (σ 5 n : ℤ)

/-- The integral series maps to the actual width-one expansion of `E₆`. -/
theorem map_E6SeriesInt_complex :
    PowerSeries.map (Int.castRingHom ℂ) E6SeriesInt = qExpansion 1 ModularForm.E₆ := by
  ext n
  have h := E_qExpansion_coeff (k := 6) (by decide) ⟨3, rfl⟩ n
  change (qExpansion 1 ModularForm.E₆).coeff n = _ at h
  rw [PowerSeries.coeff_map, E6SeriesInt, PowerSeries.coeff_mk, h]
  split_ifs <;>
    norm_num [show bernoulli 6 = 1 / 42 by decide +kernel]

@[simp] theorem constantCoeff_E4SeriesInt : E4SeriesInt.constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]
  simp [E4SeriesInt]

/-- The first nonconstant coefficient of the normalized weight-four series. -/
@[simp] theorem coeff_one_E4SeriesInt : E4SeriesInt.coeff 1 = 240 := by
  norm_num [E4SeriesInt]

@[simp] theorem constantCoeff_E6SeriesInt : E6SeriesInt.constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]
  simp [E6SeriesInt]

/-- The formal discriminant expansion over any commutative ring. -/
@[expose] noncomputable def deltaSeries (R : Type*) [CommRing R] : PowerSeries R :=
  PowerSeries.X * etaProduct R ^ 24

/-- The formal discriminant's coefficients commute with change of rings. -/
@[simp] theorem map_deltaSeries {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    PowerSeries.map f (deltaSeries R) = deltaSeries S := by
  simp [deltaSeries]

/-- The formal discriminant is the actual width-one expansion of `Δ`. -/
theorem qExpansion_discriminant_eq_deltaSeries :
    qExpansion 1 ModularForm.discriminant = deltaSeries ℂ := by
  have hc : qExpansion 1 ModularForm.discriminant =
      complexTaylor (cuspFunction 1 ModularForm.discriminant) := by
    ext n
    rw [qExpansion_coeff, coeff_complexTaylor, div_eq_mul_inv, mul_comm]
  have heq : cuspFunction 1 ModularForm.discriminant =ᶠ[𝓝 (0 : ℂ)]
      (fun q ↦ q * etaProductAnalytic q ^ 24) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with q hq
    have hm := ModularForm.multipliable_one_sub_pow (by simpa using hq : ‖q‖ < 1)
    simpa only [etaProductAnalytic, hm.tprod_pow] using
      ModularForm.discriminant_cuspFunction_eqOn hq
  have he : AnalyticAt ℂ etaProductAnalytic 0 :=
    differentiableOn_etaProductAnalytic.analyticAt (Metric.isOpen_ball.mem_nhds (by simp))
  have hx : complexTaylor (fun q : ℂ ↦ q) = (PowerSeries.X : PowerSeries ℂ) := by
    simpa using complexTaylor_eval (Polynomial.X : Polynomial ℂ)
  rw [hc, complexTaylor_eq_of_eventuallyEq heq,
    complexTaylor_mul (f := fun q : ℂ ↦ q) analyticAt_id (he.fun_pow 24), hx,
    complexTaylor_pow he,
    complexTaylor_etaProductAnalytic, deltaSeries]

/-- The discriminant expansion is integral. -/
theorem map_deltaSeries_int_complex :
    PowerSeries.map (Int.castRingHom ℂ) (deltaSeries ℤ) =
      qExpansion 1 ModularForm.discriminant := by
  rw [map_deltaSeries, qExpansion_discriminant_eq_deltaSeries]

end NewmanParity
