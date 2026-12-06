module

public import NewmanParity.EtaSeries
public import NewmanParity.FaberSeries
import Mathlib.Tactic.NormNum

/-!
# Faber polynomials of the level-six eta quotient

Multiplying `U + 4 + 81/U` by `q` removes its pole. The normalized
series has constant coefficient one and linear coefficient zero.
-/

public section

open PowerSeries
open scoped LaurentSeries

namespace NewmanParity

/-- The regular power series `q J` at infinity. -/
@[expose] noncomputable def levelSixRegular (R : Type*) [CommRing R] : PowerSeries R :=
  etaRatio R ^ 4 * ((etaRatio R).expand 2 (by decide)) ^ 4 + 4 * X +
    81 * X ^ 2 * (etaRatioInv R ^ 4 * ((etaRatioInv R).expand 2 (by decide)) ^ 4)

@[simp] theorem constantCoeff_levelSixRegular (R : Type*) [CommRing R] :
    (levelSixRegular R).constantCoeff = 1 := by
  simp [levelSixRegular]

/-- The regular expansion of the eta Hauptmodul commutes with coefficient maps. -/
@[simp] theorem map_levelSixRegular {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    PowerSeries.map f (levelSixRegular R) = levelSixRegular S := by
  simp only [levelSixRegular, map_add, map_mul, map_pow, map_ofNat, PowerSeries.map_X,
    PowerSeries.map_expand, map_etaRatio, map_etaRatioInv]

private theorem coeff_one_etaProduct (R : Type*) [CommRing R] :
    (etaProduct R).coeff 1 = -1 := by
  have h' := PowerSeries.coeff_pentagonalSeries_pentagonal R (1 : ℤ)
  rw [show pentagonal 1 = 1 by norm_num [pentagonal_def]] at h'
  simpa [etaProduct] using h'

theorem coeff_one_etaRatio (R : Type*) [CommRing R] : (etaRatio R).coeff 1 = -1 := by
  let B := (etaProduct R).expand 3 (by decide)
  have hB : B.constantCoeff = 1 := by simp [B]
  have h1 : B.coeff 1 = 0 := by simp [B, coeff_expand]
  have h := congrArg (PowerSeries.coeff 1) (PowerSeries.invOfUnit_mul B 1 hB)
  rw [coeff_one_mul] at h
  simp [hB, h1] at h
  simp [etaRatio, ← show B = (etaProduct R).expand 3 (by decide) from rfl, coeff_one_mul,
    coeff_one_etaProduct, h, constantCoeff_invOfUnit]

/-- The addition of `4` cancels the constant term of `U`. -/
@[simp] theorem coeff_one_levelSixRegular (R : Type*) [CommRing R] :
    (levelSixRegular R).coeff 1 = 0 := by
  have h₂ : ((etaRatio R).expand 2 (by decide)).coeff 1 = 0 := by
    simp [coeff_expand]
  have hlast (B : PowerSeries R) : (81 * X ^ 2 * B).coeff 1 = 0 := by
    rw [mul_assoc, coeff_one_mul, coeff_one_mul (X ^ 2), coeff_one_pow]
    simp
  simp [levelSixRegular, coeff_one_mul, coeff_one_pow, h₂,
    coeff_one_etaRatio, hlast]

/-- The formal level-six series is the normalized series divided by `q`. -/
theorem levelSixJ_eq_single_mul_regular (R : Type*) [CommRing R] :
    levelSixJ R = HahnSeries.single (-1 : ℤ) 1 * (levelSixRegular R : LaurentSeries R) := by
  have h : (HahnSeries.single (-1 : ℤ) 1 : LaurentSeries R) * (X : PowerSeries R) = 1 := by
    rw [HahnSeries.ofPowerSeries_X, HahnSeries.single_mul_single]
    simp [HahnSeries.single_zero_one]
  simp only [levelSixJ, levelSixU, levelSixUInv, levelSixRegular, PowerSeries.coe_add,
    PowerSeries.coe_mul, PowerSeries.coe_pow, map_ofNat, mul_add]
  rw [show (HahnSeries.single (-1 : ℤ) 1 : LaurentSeries R) * (4 * (X : PowerSeries R)) = 4 by
    rw [mul_left_comm, h, mul_one]]
  have h₂ : (HahnSeries.single (-1 : ℤ) 1 : LaurentSeries R) *
      ((X : PowerSeries R) : LaurentSeries R) ^ 2 = HahnSeries.single 1 1 := by
    rw [pow_two, ← mul_assoc, h, one_mul, HahnSeries.ofPowerSeries_X]
  congr 1
  rw [← h₂]
  ac_rfl

/-- The Faber polynomial in `J` with polar part `q⁻ⁿ`. -/
@[expose] noncomputable def levelSixFaber (R : Type*) [CommRing R] (n : ℕ) : Polynomial R :=
  faberPolynomial (levelSixRegular R) n

/-- Evaluation at the actual eta quotient gives the required polar part. -/
theorem eval₂_levelSixFaber_polar (R : Type*) [CommRing R] (n : ℕ) :
    ∃ B : PowerSeries R, B.constantCoeff = 0 ∧
      (levelSixFaber R n).eval₂ HahnSeries.C (levelSixJ R) =
        (HahnSeries.single (-1 : ℤ) 1 : LaurentSeries R) ^ n + (B : LaurentSeries R) := by
  rw [levelSixJ_eq_single_mul_regular]
  exact eval₂_faberPolynomial_polar _ (constantCoeff_levelSixRegular R) n

end NewmanParity
