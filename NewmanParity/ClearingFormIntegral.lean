module

public import NewmanParity.ClearingForm
public import NewmanParity.LevelOneIntegral
public import Mathlib.RingTheory.PowerSeries.Order

/-!
# Integral reduction of the polynomial clearing factor

For an integer polynomial the clearing factor has an integral width-one
expansion. If the polynomial is monic, multiplying by this factor does not
alter the first nonzero coefficient index modulo two.
-/

public section

namespace NewmanParity

open Polynomial UpperHalfPlane
open scoped BigOperators

/-- Integral width-one expansion of the clearing form of an integer polynomial. -/
noncomputable def polynomialClearingSeriesInt (H : ℤ[X]) : PowerSeries ℤ :=
  ∑ i ∈ Finset.range (H.natDegree + 1), PowerSeries.C (H.coeff i) *
    E4SeriesInt ^ (3 * i) * deltaSeries ℤ ^ (H.natDegree - i)

/-- The stated integer series maps to the analytic form's width-one expansion. -/
theorem map_polynomialClearingSeriesInt_complex (H : ℤ[X]) :
    PowerSeries.map (Int.castRingHom ℂ) (polynomialClearingSeriesInt H) =
      qExpansion 1 (polynomialClearingForm (H.map (Int.castRingHom ℂ))) := by
  have hdeg : (H.map (Int.castRingHom ℂ)).natDegree = H.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective H
  simp only [polynomialClearingSeriesInt, map_sum, map_mul, map_pow, PowerSeries.map_C,
    map_E4SeriesInt_complex, map_deltaSeries_int_complex, qExpansion_polynomialClearingForm,
    hdeg, Polynomial.coeff_map]

/-- Modulo two the factors from the weight-four Eisenstein series disappear. -/
theorem map_polynomialClearingSeriesInt_modTwo (H : ℤ[X]) :
    PowerSeries.map (Int.castRingHom (ZMod 2)) (polynomialClearingSeriesInt H) =
      ∑ i ∈ Finset.range (H.natDegree + 1), PowerSeries.C (H.coeff i : ZMod 2) *
        deltaSeries (ZMod 2) ^ (H.natDegree - i) := by
  simp [polynomialClearingSeriesInt, map_sum]

/-- The integral expansion has constant term one for monic polynomials. -/
theorem constantCoeff_polynomialClearingSeriesInt_monic {H : ℤ[X]} (hH : H.Monic) :
    (polynomialClearingSeriesInt H).constantCoeff = 1 := by
  apply Int.cast_injective (α := ℂ)
  have h := congrArg (PowerSeries.coeff 0) (map_polynomialClearingSeriesInt_complex H)
  simp only [PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff] at h
  change ((polynomialClearingSeriesInt H).constantCoeff : ℂ) = _ at h
  rw [constantCoeff_qExpansion_polynomialClearingForm_monic (hH.map (Int.castRingHom ℂ))] at h
  simpa using h

/-- Multiplication by the reduced monic clearing factor preserves the mod-two order. -/
theorem order_mul_map_polynomialClearingSeriesInt_modTwo {H : ℤ[X]} (hH : H.Monic)
    (f : PowerSeries (ZMod 2)) :
    (f * PowerSeries.map (Int.castRingHom (ZMod 2)) (polynomialClearingSeriesInt H)).order =
      f.order := by
  have hc : (PowerSeries.map (Int.castRingHom (ZMod 2))
      (polynomialClearingSeriesInt H)).constantCoeff = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_polynomialClearingSeriesInt_monic hH,
      map_one]
  have h₀ : (PowerSeries.map (Int.castRingHom (ZMod 2))
      (polynomialClearingSeriesInt H)).order = 0 := by
    by_contra hz
    exact one_ne_zero (hc.symm.trans (PowerSeries.order_ne_zero_iff_constCoeff_eq_zero.mp hz))
  rw [PowerSeries.order_mul, h₀, add_zero]

end NewmanParity
