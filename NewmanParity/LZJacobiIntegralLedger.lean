module

public import NewmanParity.JacobiIntegralGenerators
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# An integral Laurent ledger after clearing only a power of three

The exact quartic divisibility of `b−a` and the fact that each divisor term
`5d³+7d⁵` is divisible by four remove all powers of two from Zagier's
ratio formula. Multiplication by `3^6` clears the remaining possible
odd denominators in every degree.
-/

public section

open Complex UpperHalfPlane ModularForm Filter PowerSeries MeasureTheory
open scoped Real Topology ArithmeticFunction.sigma

namespace NewmanParity

/-- The rescaled index-six numerator, with the quarter-difference `v` and
quarter divisor sum `h` in place of the respective twelfth parts. -/
@[expose] def zagierJacobiSixOddClearedIntegral {R : Type*} [CommRing R]
    (a v e f h : R) : R :=
  a ^ 6 * (3^5 * (-500 * e ^ 3 + 350 * e ^ 2 * f) + 3^4 * 42 * f * h) +
    a ^ 5 * v * (3^4 * (-6000 * e ^ 3 + 175 * e ^ 2 + 350 * e * f + 294 * f ^ 2) + 3^3 * 3 * h) +
    a ^ 4 * v ^ 2 * (3^3 * (3000 * e ^ 2 + 2100 * e * f) + 3^2 * 60 * h) +
    a ^ 3 * v ^ 3 * (3^2 * (12000 * e ^ 2 + 150 * e + 210 * f)) +
    a ^ 2 * v ^ 4 * (3 * (300 * e + 630 * f)) + a * v ^ 5 * (720 * e + 3)

private theorem oddClearedIntegral_spec {R : Type*} [CommRing R] (a v e f h : R)
    (hh : 4 * h = 5 * e + 7 * f) :
    3 ^ 6 * zagierJacobiSixNumerator a (a + 4 * v) (1 + 240 * e) (1 - 504 * f) =
      12 ^ 5 * zagierJacobiSixOddClearedIntegral a v e f h := by
  unfold zagierJacobiSixNumerator zagierJacobiSixOddClearedIntegral
  linear_combination -62208 * a ^ 4 * (3^5 * 14 * a ^ 2 * f + 3^4 * a * v + 3^3 * 20 * v^2) * hh

@[simp] private theorem map_oddClearedIntegral {R S : Type*} [CommRing R] [CommRing S]
    (g : R →+* S) (a v e f h : R) :
    g (zagierJacobiSixOddClearedIntegral a v e f h) =
      zagierJacobiSixOddClearedIntegral (g a) (g v) (g e) (g f) (g h) := by
  simp only [zagierJacobiSixOddClearedIntegral, map_add, map_mul, map_pow, map_neg, map_ofNat]

/-- Odd denominator clearing does not change the binary Jacobi polynomial. -/
theorem zagierJacobiSixOddClearedIntegral_charTwo {R : Type*} [CommRing R] [CharP R 2]
    (a v e f h : R) :
    zagierJacobiSixOddClearedIntegral a v e f h = a * v ^ 5 + a ^ 5 * v * (e ^ 2 + h) := by
  rw [← zagierJacobiSixIntegral_charTwo a v e f h]
  have h2 : (2 : R) = 0 := CharP.cast_eq_zero R 2
  have h3 : (3 : R) = 1 := by linear_combination h2
  simp only [zagierJacobiSixOddClearedIntegral, zagierJacobiSixIntegral, h3, one_pow, one_mul]
  ring

/-- The divisor-sum tail with zero constant coefficient. -/
@[expose] noncomputable def jacobiEisensteinTailInt (k : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n ↦ if n = 0 then 0 else (σ k n : ℤ)

/-- The divisor-sum combination `(5σ₃+7σ₅)/4` with zero constant coefficient. -/
@[expose] noncomputable def jacobiMixedTailInt : PowerSeries ℤ :=
  PowerSeries.mk fun n ↦ if n = 0 then 0 else (5 * (σ 3 n : ℤ) + 7 * (σ 5 n : ℤ)) / 4

private theorem four_dvd_sigma_mix (n : ℕ) : (4 : ℤ) ∣ (5 * (σ 3 n : ℤ) + 7 * (σ 5 n : ℤ)) := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp
  push_cast
  simp only [ArithmeticFunction.sigma_apply, Nat.cast_sum, Nat.cast_pow]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  have h : ∀ x : ZMod 4, 5 * x^3 + 7 * x^5 = 0 := by decide +kernel
  exact Finset.sum_eq_zero fun d _ ↦ h d

private theorem mixedTail_spec_int :
    4 * jacobiMixedTailInt = 5 * jacobiEisensteinTailInt 3 + 7 * jacobiEisensteinTailInt 5 := by
  ext n
  simp only [jacobiMixedTailInt, jacobiEisensteinTailInt, ← map_ofNat C, coeff_C_mul, coeff_mk,
    map_add]
  split_ifs with h
  · simp
  · rw [mul_comm 4, Int.ediv_mul_cancel (four_dvd_sigma_mix n)]

private theorem E4SeriesInt_eq_tail : E4SeriesInt = 1 + 240 * jacobiEisensteinTailInt 3 := by
  ext n
  simp only [E4SeriesInt, jacobiEisensteinTailInt, ← map_ofNat C, coeff_mk, coeff_one,
    coeff_C_mul, map_add]
  split_ifs <;> norm_num

private theorem E6SeriesInt_eq_tail : E6SeriesInt = 1 - 504 * jacobiEisensteinTailInt 5 := by
  ext n
  simp only [E6SeriesInt, jacobiEisensteinTailInt, ← map_ofNat C, coeff_mk, coeff_one,
    coeff_C_mul, map_sub]
  split_ifs <;> simp [neg_mul]

/-- Place an integral `q`-series into the `t`-series coefficient ring using `q=t²`. -/
@[expose] noncomputable def jacobiLiftQSeries (R : Type*) [CommRing R] :
    PowerSeries ℤ →+* PowerSeries R :=
  (PowerSeries.expand 2 (by decide)).toRingHom.comp (PowerSeries.map (Int.castRingHom R))

@[simp] private theorem map_jacobiLiftQSeries {R S : Type*} [CommRing R] [CommRing S]
    (g : R →+* S) (p : PowerSeries ℤ) : PowerSeries.map g (jacobiLiftQSeries R p) =
      jacobiLiftQSeries S p := by
  simp only [jacobiLiftQSeries, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    PowerSeries.map_expand]
  rw [← RingHom.comp_apply, ← PowerSeries.map_comp]
  congr 2
  ext n
  simp

/-- The formal Taylor ledger for the odd multiple `3^6` of the actual form,
written solely by integral operations. -/
@[expose] noncomputable def zagierJacobiSixOddClearedTaylor {R : Type*} [CommRing R]
    (z zi : R) : PowerSeries R :=
  zagierJacobiSixOddClearedIntegral (jacobiGeneratorATaylor z zi)
    (jacobiGeneratorQuarterDifference z zi)
    (jacobiLiftQSeries R (jacobiEisensteinTailInt 3))
    (jacobiLiftQSeries R (jacobiEisensteinTailInt 5)) (jacobiLiftQSeries R jacobiMixedTailInt)

/-- The integral Taylor ledger is natural in its Laurent coefficient ring. -/
@[simp] theorem map_zagierJacobiSixOddClearedTaylor {R S : Type*} [CommRing R] [CommRing S]
    (g : R →+* S) (z zi : R) : PowerSeries.map g (zagierJacobiSixOddClearedTaylor z zi) =
      zagierJacobiSixOddClearedTaylor (g z) (g zi) := by
  simp [zagierJacobiSixOddClearedTaylor]

/-- The exact complex Taylor series of the cusp after odd clearing is the
Taylor ledger of integral Laurent expressions. -/
theorem complexTaylor_zagierJacobiSixCuspT_oddCleared {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    3^6 * complexTaylor (zagierJacobiSixCuspT ζ) = zagierJacobiSixOddClearedTaylor ζ ζ⁻¹ := by
  rw [complexTaylor_zagierJacobiSixCuspT hζ, zagierJacobiSixTaylor,
    jacobiGeneratorBTaylor_eq_add_four]
  let L := jacobiLiftQSeries ℂ
  let e := L (jacobiEisensteinTailInt 3)
  let f := L (jacobiEisensteinTailInt 5)
  let h := L jacobiMixedTailInt
  let a := jacobiGeneratorATaylor ζ ζ⁻¹
  let v := jacobiGeneratorQuarterDifference ζ ζ⁻¹
  change 3^6 * (zagierJacobiSixNumerator a (a + 4 * v) (L E4SeriesInt) (L E6SeriesInt) *
    C ((12 : ℂ)⁻¹ ^ 5)) = zagierJacobiSixOddClearedIntegral a v e f h
  have h4 : 4 * h = 5 * e + 7 * f := by
    simpa only [e, f, h, map_mul, map_add, map_ofNat] using congrArg L mixedTail_spec_int
  rw [E4SeriesInt_eq_tail, E6SeriesInt_eq_tail, map_add, map_sub, map_one, map_mul, map_mul,
    map_ofNat, map_ofNat, ← mul_assoc, oddClearedIntegral_spec a v e f h h4, mul_comm (12^5),
    mul_assoc]
  have h12 : (12^5 : PowerSeries ℂ) * C ((12 : ℂ)⁻¹ ^ 5) = 1 := by
    rw [← map_ofNat C, ← map_pow, ← map_mul, ← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow,
      map_one]
  rw [h12, mul_one]

private noncomputable def jacobiLaurentEval (x : AddCircle (1 : ℝ)) :
    AddMonoidAlgebra ℤ ℤ →ₐ[ℤ] ℂ :=
  AddMonoidAlgebra.lift ℤ ℂ ℤ {
    toFun := fun r ↦ AddCircle.fourier r.toAdd x
    map_one' := by change AddCircle.fourier 0 x = 1; simp
    map_mul' := by
      intro a b
      change AddCircle.fourier (a.toAdd + b.toAdd) x = _
      rw [AddCircle.fourier_add] }

private theorem jacobiLaurentEval_single (x : AddCircle (1 : ℝ)) (r : ℤ) :
    jacobiLaurentEval x (AddMonoidAlgebra.single r 1) = AddCircle.fourier r x := by
  rw [jacobiLaurentEval, AddMonoidAlgebra.lift_single]
  simp

local instance : Fact (0 < (1 : ℝ)) := ⟨Real.zero_lt_one⟩

private theorem fourierCoeff_jacobiLaurentEval (P : AddMonoidAlgebra ℤ ℤ) (r : ℤ) :
    AddCircle.fourierCoeff (fun x ↦ jacobiLaurentEval x P) r = (P.coeff r : ℂ) := by
  classical
  let f (j : ℤ) (x : AddCircle (1 : ℝ)) := (P.coeff j : ℂ) * AddCircle.fourier j x
  have hsum : (fun x ↦ jacobiLaurentEval x P) = ∑ j ∈ P.coeff.support, f j := by
    funext x
    rw [Finset.sum_apply, jacobiLaurentEval, AddMonoidAlgebra.lift_apply', Finsupp.sum]
    simp [f]
  have hf (j : ℤ) : Integrable (f j) AddCircle.haarAddCircle :=
    Continuous.integrable_of_hasCompactSupport
      (continuous_const.mul (map_continuous (AddCircle.fourier j))) (.of_compactSpace _)
  rw [hsum, AddCircle.fourierCoeff_sum _ _ (fun i _ ↦ hf i), Finset.sum_apply]
  simp only [f, AddCircle.fourierCoeff_const_mul, AddCircle.fourierCoeff_fourier]
  rw [Finset.sum_eq_single r]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · intro hj
    rw [Finsupp.notMem_support_iff.mp hj]
    simp

private noncomputable def zagierJacobiSixLaurentLedger : PowerSeries (AddMonoidAlgebra ℤ ℤ) :=
  zagierJacobiSixOddClearedTaylor (AddMonoidAlgebra.single 1 1) (AddMonoidAlgebra.single (-1) 1)

/-- The integer Laurent coefficient of the odd-cleared Jacobi form, with
the degree doubled to account for `q=t²`. -/
noncomputable def zagierJacobiSixOddClearedCoeff (n : ℕ) (r : ℤ) : ℤ :=
  (zagierJacobiSixLaurentLedger.coeff (2*n)).coeff r

private theorem jacobiLaurentEval_oddCleared_row (n : ℕ) (x : ℝ) :
    jacobiLaurentEval (x : AddCircle (1 : ℝ)) (zagierJacobiSixLaurentLedger.coeff (2*n)) =
      (3 : ℂ)^6 * (qExpansion 1 (fun τ ↦ zagierJacobiSix τ (x : ℂ))).coeff n := by
  let y : AddCircle (1 : ℝ) := x
  let ζ := exp (2 * π * I * (x : ℂ))
  let f := fun τ : ℍ ↦ zagierJacobiSix τ (x : ℂ)
  have hζ : AddCircle.fourier 1 y = ζ := by
    change AddCircle.fourier 1 (x : AddCircle (1 : ℝ)) = ζ
    rw [AddCircle.fourier_coe_apply]
    simp [ζ]
  have hu : ‖ζ‖ = 1 := by rw [← hζ, AddCircle.fourier_apply, Circle.norm_coe]
  have hT : (complexTaylor (cuspFunction 1 f)).expand 2 (by decide) =
      complexTaylor (zagierJacobiSixCuspT ζ) := by
    rw [← complexTaylor_sq (analyticAt_zagierJacobiSixCusp hu)]
    exact complexTaylor_eq_of_eventuallyEq (zagierJacobiSixCusp_eq_sq hu)
  have hM : PowerSeries.map (jacobiLaurentEval y).toRingHom zagierJacobiSixLaurentLedger =
      3^6 * (complexTaylor (cuspFunction 1 f)).expand 2 (by decide) := by
    unfold zagierJacobiSixLaurentLedger
    rw [map_zagierJacobiSixOddClearedTaylor]
    change zagierJacobiSixOddClearedTaylor (jacobiLaurentEval y (AddMonoidAlgebra.single 1 1))
      (jacobiLaurentEval y (AddMonoidAlgebra.single (-1) 1)) = _
    rw [jacobiLaurentEval_single, jacobiLaurentEval_single, fourier_neg_one, hζ]
    rw [hT, complexTaylor_zagierJacobiSixCuspT_oddCleared hu]
  have h := congrArg (PowerSeries.coeff (2*n)) hM
  rw [PowerSeries.coeff_map, show (3^6 : PowerSeries ℂ) = C ((3 : ℂ)^6) by simp only [map_pow,
    map_ofNat], PowerSeries.coeff_C_mul, PowerSeries.coeff_expand_mul,
    complexTaylor_cuspFunction] at h
  exact h

/-- Every canonical complex Taylor/Haar coefficient of the actual Jacobi
form is an integer after multiplication by the fixed odd factor `3^6`. -/
theorem zagierJacobiSixActualCoeff_oddCleared (n : ℕ) (r : ℤ) :
    3^6 * zagierJacobiSixActualCoeff n r = (zagierJacobiSixOddClearedCoeff n r : ℂ) := by
  let P := zagierJacobiSixLaurentLedger.coeff (2*n)
  rw [zagierJacobiSixActualCoeff, ← AddCircle.fourierCoeff_const_mul]
  change _ = (P.coeff r : ℂ)
  rw [← fourierCoeff_jacobiLaurentEval]
  congr 1
  funext y
  let x := AddCircle.equivIoc (1 : ℝ) 0 y
  have hxy : ((x : ℝ) : AddCircle (1 : ℝ)) = y := AddCircle.coe_equivIoc (a := (0 : ℝ))
  rw [← hxy, AddCircle.liftIoc_coe_apply x.property, jacobiLaurentEval_oddCleared_row]

/-- The finite elliptic support in a single width-one `q`-row. -/
noncomputable def zagierJacobiSixEllipticSupport (n : ℕ) : Finset ℤ :=
  (zagierJacobiSixLaurentLedger.coeff (2*n)).coeff.support

/-- The finite Laurent ledger lists exactly the nonzero actual frequencies. -/
theorem mem_zagierJacobiSixEllipticSupport (n : ℕ) (r : ℤ) :
    r ∈ zagierJacobiSixEllipticSupport n ↔ zagierJacobiSixActualCoeff n r ≠ 0 := by
  rw [zagierJacobiSixEllipticSupport, Finsupp.mem_support_iff]
  change zagierJacobiSixOddClearedCoeff n r ≠ 0 ↔ _
  rw [← Int.cast_ne_zero (α := ℂ), ← zagierJacobiSixActualCoeff_oddCleared, mul_ne_zero_iff]
  simp

/-- The actual value of a fixed width-one `q`-coefficient is a finite
Laurent polynomial in the exponential of the real elliptic argument. -/
theorem qExpansion_zagierJacobiSix_eq_elliptic_sum (n : ℕ) (x : ℝ) :
    (qExpansion 1 (fun τ ↦ zagierJacobiSix τ (x : ℂ))).coeff n =
      ∑ r ∈ zagierJacobiSixEllipticSupport n,
        zagierJacobiSixActualCoeff n r * exp (2 * π * I * (r : ℂ) * (x : ℂ)) := by
  let P := zagierJacobiSixLaurentLedger.coeff (2*n)
  have h := jacobiLaurentEval_oddCleared_row n x
  change jacobiLaurentEval (x : AddCircle (1 : ℝ)) P = _ at h
  have hsum : jacobiLaurentEval (x : AddCircle (1 : ℝ)) P =
      ∑ r ∈ zagierJacobiSixEllipticSupport n,
        ((zagierJacobiSixOddClearedCoeff n r : ℤ) : ℂ) *
          exp (2 * π * I * (r : ℂ) * (x : ℂ)) := by
    rw [jacobiLaurentEval, AddMonoidAlgebra.lift_apply', Finsupp.sum]
    apply Finset.sum_congr rfl
    intro r _
    change (algebraMap ℤ ℂ) (P.coeff r) * AddCircle.fourier r (x : AddCircle (1 : ℝ)) = _
    rw [AddCircle.fourier_coe_apply]
    change ((P.coeff r : ℤ) : ℂ) * _ = _
    simp only [ofReal_one, div_one]
    congr 2
  apply mul_left_cancel₀ (by norm_num : (3 : ℂ)^6 ≠ 0)
  rw [← h, hsum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [← zagierJacobiSixActualCoeff_oddCleared, mul_assoc]

/-- Reduce the integral Laurent coefficient directly in the binary Taylor
ledger, so the reduction never divides by the original denominator. -/
theorem cast_zagierJacobiSixOddClearedCoeff (n : ℕ) (r : ℤ) :
    (zagierJacobiSixOddClearedCoeff n r : ZMod 2) =
      ((zagierJacobiSixOddClearedTaylor (AddMonoidAlgebra.single 1 1 : AddMonoidAlgebra (ZMod 2) ℤ)
        (AddMonoidAlgebra.single (-1) 1)).coeff (2*n)).coeff r := by
  let f := Int.castRingHom (ZMod 2)
  let F := AddMonoidAlgebra.mapRingHom ℤ f
  change f (zagierJacobiSixLaurentLedger.coeff (2*n) |>.coeff r) = _
  rw [← AddMonoidAlgebra.coeff_mapRingHom, show AddMonoidAlgebra.mapRingHom ℤ f = F from rfl,
    ← PowerSeries.coeff_map, zagierJacobiSixLaurentLedger, map_zagierJacobiSixOddClearedTaylor]
  simp only [F, AddMonoidAlgebra.mapRingHom_single, map_one]

end NewmanParity
