module

public import NewmanParity.EtaCalculus
public import NewmanParity.LevelSixFaber
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.Ring

/-!
# Laurent logarithmic derivatives and Faber traces

The polynomial product is over a finite index set of values, not over a
set of distinct roots. Thus the identity retains multiplicity.
-/

public section

open PowerSeries
open scoped LaurentSeries

namespace NewmanParity

/-- On regular series the Laurent Euler operator agrees with `q d/dq`. -/
theorem eulerTheta_coe {R : Type*} [CommRing R] (A : PowerSeries R) :
    eulerTheta R (A : LaurentSeries R) = ((X * d⁄dX A : PowerSeries R) : LaurentSeries R) := by
  ext j
  by_cases hj : j < 0
  · rw [coeff_eulerTheta, PowerSeries.coeff_coe, ite_eq_left hj, mul_zero,
      PowerSeries.coeff_coe, ite_eq_left hj]
  · lift j to ℕ using le_of_not_gt hj
    rw [coeff_eulerTheta, LaurentSeries.coeff_coe_powerSeries, LaurentSeries.coeff_coe_powerSeries]
    cases j with
    | zero => simp
    | succ j =>
        rw [← pow_one (X : PowerSeries R), coeff_X_pow_mul, coeff_derivative]
        simp [mul_comm, Nat.cast_succ]

private noncomputable abbrev polar {R : Type*} [CommRing R] (A : PowerSeries R) : LaurentSeries R :=
  HahnSeries.single (-1 : ℤ) 1 * (A : LaurentSeries R)

private theorem coeff_neg_one_polar {R : Type*} [CommRing R] (A : PowerSeries R) :
    (polar A).coeff (-1) = A.constantCoeff := by
  rw [HahnSeries.coeff_single_mul, one_mul]
  change (A : LaurentSeries R).coeff ((0 : ℕ) : ℤ) = _
  rw [LaurentSeries.coeff_coe_powerSeries, coeff_zero_eq_constantCoeff_apply]

private theorem polar_sub_const {R : Type*} [CommRing R] (A : PowerSeries R) (x : R) :
    polar A - HahnSeries.C x = polar (faberFactor A x) := by
  have hp : (HahnSeries.single (-1 : ℤ) 1 : LaurentSeries R) *
      ((X : PowerSeries R) : LaurentSeries R) = 1 := by
    rw [HahnSeries.ofPowerSeries_X, HahnSeries.single_mul_single]
    simp [HahnSeries.single_zero_one]
  unfold polar
  simp only [faberFactor, PowerSeries.coe_sub, PowerSeries.coe_mul, HahnSeries.ofPowerSeries_C,
    mul_sub]
  rw [mul_left_comm _ (HahnSeries.C x), hp, mul_one]

private theorem eulerTheta_polar {R : Type*} [CommRing R] (A : PowerSeries R) :
    eulerTheta R (polar A) = - polar (A - X * d⁄dX A) := by
  have hsing : eulerTheta R (HahnSeries.single (-1 : ℤ) 1) =
      -(HahnSeries.single (-1 : ℤ) 1 : LaurentSeries R) := by
    ext i
    by_cases hi : i = -1 <;> simp [hi]
  unfold polar
  rw [eulerTheta_mul, hsing, eulerTheta_coe, PowerSeries.coe_sub, mul_sub, neg_sub, neg_mul,
    sub_eq_add_neg, add_comm]

private theorem coe_faberSeries_eq_neg_logDerivative {K : Type*} [Field K]
    (A : PowerSeries K) (hA : A.constantCoeff = 1) (x : K) :
    (faberSeries A x : LaurentSeries K) =
      - eulerTheta K (polar A - HahnSeries.C x) / (polar A - HahnSeries.C x) := by
  have hF : (faberFactor A x).constantCoeff = 1 := (constantCoeff_faberFactor A x).trans hA
  have hne : polar (faberFactor A x) ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero (by
    rw [coeff_neg_one_polar, hF]; exact one_ne_zero)
  have hC : eulerTheta K (HahnSeries.C (Γ := ℤ) x) = 0 := by
    ext i
    by_cases hi : i = 0 <;> simp [HahnSeries.C_apply, hi]
  rw [show eulerTheta K (polar A - HahnSeries.C x) = eulerTheta K (polar A) by
    rw [← eulerDerivation_apply, map_sub, eulerDerivation_apply, eulerDerivation_apply, hC,
      sub_zero],
    polar_sub_const, eulerTheta_polar, neg_neg, eq_div_iff hne]
  have hmul : faberSeries A x * faberFactor A x = A - X * d⁄dX A := by
    rw [faberSeries, mul_assoc, invOfUnit_mul _ _ hF, mul_one]
  rw [mul_left_comm, ← PowerSeries.coe_mul, hmul]

private theorem sum_neg_logDerivative_prod {K ι : Type*} [Field K] (s : Finset ι)
    (v : ι → LaurentSeries K) (hv : ∀ i ∈ s, v i ≠ 0) :
    (∑ i ∈ s, - eulerTheta K (v i) / v i) =
      - eulerTheta K (∏ i ∈ s, v i) / (∏ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [← eulerDerivation_apply]
  | @insert i s hi ih =>
      have h₁ : v i ≠ 0 := hv i (Finset.mem_insert_self i s)
      have h₂ : ∀ j ∈ s, v j ≠ 0 := fun j hj => hv j (Finset.mem_insert_of_mem hj)
      have h₃ : (∏ j ∈ s, v j) ≠ 0 := Finset.prod_ne_zero_iff.mpr h₂
      rw [Finset.sum_insert hi, Finset.prod_insert hi, ih h₂, eulerTheta_mul]
      field_simp
      ring

/-- The positive Fourier coefficients of the negative logarithmic derivative
of the value polynomial evaluated at `J` are the corresponding Faber sums. -/
theorem coeff_neg_logDerivative_levelSix_valueProduct {K ι : Type*} [Field K]
    (s : Finset ι) (v : ι → K) (n : ℕ) :
    let P := ∏ i ∈ s, (Polynomial.X - Polynomial.C (v i))
    let F := P.eval₂ HahnSeries.C (levelSixJ K)
    (-eulerTheta K F / F).coeff (n : ℤ) =
      ∑ i ∈ s, (levelSixFaber K n).eval (v i) := by
  let A := levelSixRegular K
  have hA : A.constantCoeff = 1 := constantCoeff_levelSixRegular K
  have hne (i : ι) (_ : i ∈ s) : polar A - HahnSeries.C (v i) ≠ 0 := by
    rw [polar_sub_const]
    apply HahnSeries.ne_zero_of_coeff_ne_zero (g := -1)
    rw [coeff_neg_one_polar, constantCoeff_faberFactor, hA]
    exact one_ne_zero
  have he : (∏ i ∈ s, (Polynomial.X - Polynomial.C (v i))).eval₂ HahnSeries.C (levelSixJ K) =
      ∏ i ∈ s, (polar A - HahnSeries.C (v i)) := by
    change Polynomial.eval₂RingHom HahnSeries.C (levelSixJ K) _ = _
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro i _
    simp [Polynomial.eval₂_sub, levelSixJ_eq_single_mul_regular, A]
  dsimp only
  rw [he, ← sum_neg_logDerivative_prod s _ hne]
  simp_rw [← coe_faberSeries_eq_neg_logDerivative A hA]
  rw [← map_sum (HahnSeries.ofPowerSeries ℤ K), LaurentSeries.coeff_coe_powerSeries, map_sum]
  exact Finset.sum_congr rfl fun i _ => coeff_faberSeries A hA (v i) n

end NewmanParity
