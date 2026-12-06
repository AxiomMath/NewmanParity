module

public import NewmanParity.PolynomialExamples
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring

/-!
# The quoted cubic and its edge polynomial

This example verifies polynomial arithmetic for the quoted cubic. It does not
identify that literal cubic with a CM product.
-/

public section

namespace NewmanParity

open Polynomial

local notation "X₂" => (X : (ZMod 2)[X])

/-- The integer cubic quoted in the discriminant-23 example. -/
noncomputable def quotedLevelSixPolynomial23 : ℤ[X] := X ^ 3 + C 13 * X ^ 2 - C 274 * X - C 4265

/-- Reduction of the quoted integer cubic modulo two. -/
theorem quotedLevelSixPolynomial23_mod_two :
    quotedLevelSixPolynomial23.map (Int.castRingHom (ZMod 2)) = X₂ ^ 3 + X₂ ^ 2 + 1 := by
  simp only [quotedLevelSixPolynomial23, Polynomial.map_sub, Polynomial.map_add,
    Polynomial.map_pow, Polynomial.map_mul, map_X, map_C]
  norm_num
  reduce_mod_char
  simp only [map_zero, map_one]
  ring

/-- The pullback `X^deg(P) P(X + X⁻¹)`, written without negative powers. -/
noncomputable def clearedTracePolynomial (P : (ZMod 2)[X]) : (ZMod 2)[X] :=
  ∑ i ∈ Finset.range (P.natDegree + 1), C (P.coeff i) * X ^ (P.natDegree - i) * (X ^ 2 + 1) ^ i

/-- The cleared pullback agrees with the rational substitution at each nonzero argument. -/
theorem eval₂_clearedTracePolynomial {K : Type*} [Field K] (f : ZMod 2 →+* K)
    {x : K} (hx : x ≠ 0) (P : (ZMod 2)[X]) :
    (clearedTracePolynomial P).eval₂ f x = x ^ P.natDegree * P.eval₂ f (x + x⁻¹) := by
  have h : x + x⁻¹ = (x ^ 2 + 1) / x := by
    field_simp
  rw [h, clearedTracePolynomial, eval₂_finsetSum, eval₂_eq_sum_range, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ P.natDegree := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  simp only [eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, eval₂_add, eval₂_one, div_pow]
  conv_rhs => rw [← Nat.sub_add_cancel hi', pow_add]
  field_simp

/-- The pullback of the binary reduction of the quoted cubic equals the discriminant-23
edge polynomial from the explicit binary classical input. -/
theorem clearedTracePolynomial_quotedLevelSixPolynomial23 :
    clearedTracePolynomial (quotedLevelSixPolynomial23.map (Int.castRingHom (ZMod 2))) =
      edgePolynomial (X₂ ^ 3 + X₂ + 1) := by
  rw [quotedLevelSixPolynomial23_mod_two, edgePolynomial_example23]
  have hdeg : (X₂ ^ 3 + X₂ ^ 2 + 1).natDegree = 3 := by
    compute_degree <;> norm_num
  simp only [clearedTracePolynomial, hdeg, Finset.sum_range_succ, Finset.sum_range_zero,
    coeff_add, coeff_X_pow, coeff_one]
  norm_num
  ring_nf
  reduce_mod_char

end NewmanParity
