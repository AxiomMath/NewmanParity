module

public import NewmanParity.JacobiNullEta
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Ring

/-!
# The difference of the Jacobi generators at the prime two

The exact product identity for the even theta nulls rewrites the inverse
of the half theta-null in terms of the eta product. Both integer theta
nulls have twice an integral tail. Changing the sign of the elliptic
variable in the half characteristic changes its coefficients by even
multiples, so the squared ratio difference is divisible by four.
-/

public section

namespace NewmanParity

open PowerSeries

variable {R S : Type*} [CommRing R] [CommRing S]

private theorem sparse_add (e : ℕ → ℕ) (a b : ℕ → R) :
    jacobiSparseSeries e (fun m ↦ a m + b m) = jacobiSparseSeries e a + jacobiSparseSeries e b := by
  ext n
  simp only [jacobiSparseSeries, coeff_mk, map_add, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m _ ↦ by split <;> simp

private theorem sparse_const_mul (e : ℕ → ℕ) (a : ℕ → R) (c : R) :
    jacobiSparseSeries e (fun m ↦ c * a m) = C c * jacobiSparseSeries e a := by
  ext n
  simp only [jacobiSparseSeries, coeff_mk, coeff_C_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by split <;> simp

/-- The formal tail of the integer theta null at `ζ = z = ±1`. -/
@[expose] def jacobiIntegralNullTail (z : R) : PowerSeries R :=
  jacobiSparseSeries (fun m ↦ (m+1)^2) (fun m ↦ z^(m+1))

private theorem jacobiIntegralSeries_self (z : R) :
    jacobiIntegralSeries z z = 1 + 2 * jacobiIntegralNullTail z := by
  simp only [jacobiIntegralSeries, jacobiIntegralNullTail, ← map_ofNat C, ← sparse_const_mul,
    two_mul]

/-- The selected monomials in the half characteristic whose signs change
when `ζ` is sent to `-ζ`. -/
@[expose] def jacobiHalfOddSeries (z zi : R) : PowerSeries R :=
  jacobiSparseSeries (fun m ↦ m*(m+1)) (fun m ↦ if Even m then zi^(m+1) else z^m)

private theorem jacobiHalfSeries_sign (z zi : R) :
    jacobiHalfSeries z zi = jacobiHalfSeries (-z) (-zi) + 2 * jacobiHalfOddSeries z zi := by
  simp only [jacobiHalfSeries, jacobiHalfOddSeries, ← map_ofNat C, ← sparse_const_mul, ← sparse_add]
  congr 1
  funext m
  by_cases h : Even m
  · have hm : Odd (m + 1) := by obtain ⟨k, hk⟩ := h; exact ⟨k, by omega⟩
    rw [ite_eq_left h, Even.neg_pow h, Odd.neg_pow hm]
    ring
  · have hm : Odd m := Nat.not_even_iff_odd.mp h
    have h' : Even (m + 1) := by obtain ⟨k, hk⟩ := hm; exact ⟨k+1, by omega⟩
    rw [ite_eq_right h, Odd.neg_pow hm, Even.neg_pow h']
    ring

private theorem jacobiEvenNullSeries (R : Type*) [CommRing R] :
    jacobiHalfNullSeries R * jacobiIntegralSeries (1 : R) 1 * jacobiIntegralSeries (-1) (-1) =
      ((etaProduct R).expand 2 (by decide)) ^ 3 := by
  have h := congrArg (PowerSeries.map (Int.castRingHom R)) jacobiEvenNullSeries_int
  simpa only [map_mul, map_pow, PowerSeries.map_expand, map_etaProduct, map_jacobiIntegralSeries,
    map_one, map_neg, map_jacobiHalfNullSeries] using h

/-- The cube of the reciprocal of the eta product in the variable `t`. -/
@[expose] noncomputable def jacobiEtaInvCube (R : Type*) [CommRing R] : PowerSeries R :=
  (((etaProduct R).expand 2 (by decide)).invOfUnit 1)^3

private theorem jacobiHalfNull_invOfUnit :
    (jacobiHalfNullSeries R).invOfUnit 1 =
      jacobiIntegralSeries (1 : R) 1 * jacobiIntegralSeries (-1) (-1) * jacobiEtaInvCube R := by
  let I := jacobiIntegralSeries (1 : R) 1 * jacobiIntegralSeries (-1) (-1)
  let N := jacobiHalfNullSeries R
  let E := (etaProduct R).expand 2 (by decide)
  let Q := jacobiEtaInvCube R
  have hE : N * I = E^3 := by
    simpa only [N, I, E, ← mul_assoc] using jacobiEvenNullSeries R
  have hEQ : E^3 * Q = 1 := by
    change E^3 * (E.invOfUnit 1)^3 = 1
    rw [← mul_pow, mul_invOfUnit _ 1 (by simp [E]), one_pow]
  calc
    N.invOfUnit 1 = N.invOfUnit 1 * ((N * I) * Q) := by rw [hE, hEQ, mul_one]
    _ = (N.invOfUnit 1 * N) * (I * Q) := by ac_rfl
    _ = I * Q := by rw [invOfUnit_mul _ 1 (by simp [N]), one_mul]

/-- Half the difference of the normalized half-characteristic ratios. -/
@[expose] noncomputable def jacobiHalfRatioDifference (z zi : R) : PowerSeries R :=
  (jacobiHalfSeries z zi * (jacobiIntegralNullTail (1 : R) + jacobiIntegralNullTail (-1) +
      2 * jacobiIntegralNullTail (1 : R) * jacobiIntegralNullTail (-1)) +
       jacobiHalfOddSeries z zi) * jacobiEtaInvCube R

private theorem halfRatioDifference_spec (z zi : R) :
    jacobiHalfSeries z zi * (jacobiHalfNullSeries R).invOfUnit 1 =
      jacobiHalfSeries (-z) (-zi) * jacobiEtaInvCube R + 2 * jacobiHalfRatioDifference z zi := by
  rw [jacobiHalfNull_invOfUnit, jacobiIntegralSeries_self 1, jacobiIntegralSeries_self (-1),
    jacobiHalfRatioDifference]
  linear_combination jacobiEtaInvCube R * jacobiHalfSeries_sign z zi

/-- The quarter-difference `(b−a)/4` written without division by a nonunit.
It is obtained entirely by integral operations on the exact formal theta
and eta expansions. -/
@[expose] noncomputable def jacobiGeneratorQuarterDifference (z zi : R) : PowerSeries R :=
  let D := jacobiHalfRatioDifference z zi
  let G := jacobiHalfSeries (-z) (-zi) * jacobiEtaInvCube R
  C z * D * (G + D) +
    (jacobiIntegralSeries z zi * (jacobiIntegralSeries 1 1).invOfUnit 1)^2 +
    (jacobiIntegralSeries (-z) (-zi) * (jacobiIntegralSeries (-1) (-1)).invOfUnit 1)^2

/-- The actual formal generator difference has a factor four in every
coefficient ring, before specializing the Laurent variables. -/
theorem jacobiGeneratorBTaylor_eq_add_four (z zi : R) :
    jacobiGeneratorBTaylor z zi =
      jacobiGeneratorATaylor z zi + 4 * jacobiGeneratorQuarterDifference z zi := by
  rw [jacobiGeneratorATaylor, jacobiGeneratorBTaylor, halfRatioDifference_spec,
    jacobiGeneratorQuarterDifference]
  change _ = C z * (jacobiHalfSeries (-z) (-zi) * jacobiEtaInvCube R)^2 + _
  ring

/-- Change of coefficient ring for the odd-theta generator. -/
@[simp] theorem map_jacobiGeneratorATaylor (f : R →+* S) (z zi : R) :
    PowerSeries.map f (jacobiGeneratorATaylor z zi) = jacobiGeneratorATaylor (f z) (f zi) := by
  simp [jacobiGeneratorATaylor, map_invOfUnit_one]

/-- Change of coefficient ring for the degree-parametric quarter difference. -/
@[simp] theorem map_jacobiGeneratorQuarterDifference (f : R →+* S) (z zi : R) :
    PowerSeries.map f (jacobiGeneratorQuarterDifference z zi) =
      jacobiGeneratorQuarterDifference (f z) (f zi) := by
  unfold jacobiGeneratorQuarterDifference jacobiHalfRatioDifference jacobiEtaInvCube
    jacobiHalfOddSeries jacobiIntegralNullTail
  simp [map_invOfUnit_one, Function.comp_def, apply_ite, map_ofNat]

/-- In characteristic two the quarter difference reduces to the product of
the two complementary half-characteristic series times the eta reciprocal. -/
theorem jacobiGeneratorQuarterDifference_charTwo [CharP R 2] (z zi : R) :
    jacobiGeneratorQuarterDifference z zi =
      let D := jacobiHalfOddSeries z zi
      let H := jacobiHalfSeries z zi
      let Q := jacobiEtaInvCube R
      C z * (D * Q) * ((H + D) * Q) := by
  have ht : (2 : R) = 0 := CharP.cast_eq_zero R 2
  have ht' : (2 : PowerSeries R) = 0 := by rw [← map_ofNat C, ht, map_zero]
  have hneg (a : R) : -a = a := by linear_combination -a * ht
  have hself (a : PowerSeries R) : a + a = 0 := by rw [← two_mul, ht', zero_mul]
  unfold jacobiGeneratorQuarterDifference jacobiHalfRatioDifference
  simp only [hneg, ht', zero_mul, mul_zero, add_zero, hself]
  simp only [zero_add, add_assoc, hself, add_zero, add_mul]

end NewmanParity
