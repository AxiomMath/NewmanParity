module

public import NewmanParity.FirstOccurrence
public import NewmanParity.PolynomialConstruction
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring

/-!
# Explicit polynomial examples

The polynomials in these examples are explicit elements of `ZMod 2[X]`. The
identities concern their cleared transforms, reciprocal gcds, and degree gaps.
The gcd identities use factorizations and Bézout identities of the cofactors.
-/

public section

namespace NewmanParity

open Polynomial

local notation "𝔽₂" => ZMod 2
local notation "X₂" => (X : 𝔽₂[X])

private theorem edgePolynomial_eq_of_bezout {P G A B U W : 𝔽₂[X]} (hP : P.Monic) (hG : G.Monic)
    (hV : clearedJPolynomial P = G * A) (hR : reciprocalJPolynomial P = G * B)
    (hcop : A * U + B * W = 1) : edgePolynomial P = G := by
  have hforward := dvd_edgePolynomial (show G ∣ clearedJPolynomial P from ⟨A, hV⟩)
    (show G ∣ reciprocalJPolynomial P from ⟨B, hR⟩)
  have hA := edgePolynomial_dvd_clearedJPolynomial P
  have hB := edgePolynomial_dvd_reciprocalJPolynomial P
  rw [hV] at hA
  rw [hR] at hB
  have hback := dvd_add (dvd_mul_of_dvd_left hA U) (dvd_mul_of_dvd_left hB W)
  rw [mul_assoc, mul_assoc, ← mul_add, hcop, mul_one] at hback
  exact eq_of_monic_of_dvd_of_natDegree_le hG (monic_edgePolynomial hP) hforward
    (natDegree_le_of_dvd hback hG.ne_zero)

private theorem reflect_X₂ (n : ℕ) : (X₂).reflect n = X₂ ^ revAt n 1 := by
  simpa only [pow_one] using reflect_monomial n 1 (R := 𝔽₂)

local macro "ring_mod_two" : tactic => `(tactic| (ring_nf <;> reduce_mod_char <;> ring))

private theorem monic_of_coeff_natDegree_eq_one {P : 𝔽₂[X]} {h : ℕ}
    (hP : P.natDegree = h) (hc : P.coeff h = 1) : P.Monic := by
  rwa [Monic, leadingCoeff, hP]

/-- The reciprocal gcd for the explicit input in the `D = 23` example. -/
theorem edgePolynomial_example23 :
    edgePolynomial (X₂ ^ 3 + X₂ + 1) =
    X₂ ^ 6 + X₂ ^ 5 + X₂ ^ 4 + X₂ ^ 3 + X₂ ^ 2 + X₂ + 1 := by
  have hP : (X₂ ^ 3 + X₂ + 1).natDegree = 3 := by
    compute_degree
    all_goals norm_num
  have hG :
      (X₂ ^ 6 + X₂ ^ 5 + X₂ ^ 4 + X₂ ^ 3 + X₂ ^ 2 + X₂ + 1).natDegree = 6 := by
    compute_degree
    all_goals norm_num
  have hV : clearedJPolynomial (X₂ ^ 3 + X₂ + 1) =
      X₂ ^ 12 + X₂ ^ 8 + X₂ ^ 6 + X₂ ^ 4 + X₂ ^ 3 + X₂ ^ 2 + 1 := by
    simp only [clearedJPolynomial_eq_sum, hP, Finset.sum_range_succ, Finset.sum_range_zero,
      coeff_add, coeff_X_pow, coeff_X, coeff_one]
    norm_num
    ring_mod_two
  have hR :
      reciprocalJPolynomial (X₂ ^ 3 + X₂ + 1) =
      X₂ ^ 12 + X₂ ^ 10 + X₂ ^ 9 + X₂ ^ 8 + X₂ ^ 6 + X₂ ^ 4 + 1 := by
    rw [reciprocalJPolynomial_eq_reflect, hP, hV]
    simp only [reflect_add, reflect_monomial, reflect_one]
    norm_num [revAt]
    ring
  refine edgePolynomial_eq_of_bezout
    (A := X₂ ^ 6 + X₂ ^ 5 + X₂ ^ 2 + X₂ + 1)
    (B := X₂ ^ 6 + X₂ ^ 5 + X₂ ^ 4 + X₂ + 1)
    (U := X₂ ^ 5 + X₂ ^ 4 + X₂ ^ 3 + X₂ ^ 2 + X₂ + 1)
    (W := X₂ ^ 5 + X₂ ^ 4 + X₂ ^ 2)
    (monic_of_coeff_natDegree_eq_one hP ?_) (monic_of_coeff_natDegree_eq_one hG ?_) ?_ ?_ ?_
  · norm_num [coeff_add, coeff_X_pow, coeff_X, coeff_one]
  · norm_num [coeff_add, coeff_X_pow, coeff_X, coeff_one]
  · rw [hV]
    ring_mod_two
  · rw [hR]
    ring_mod_two
  · ring_mod_two

/-- The odd degree gap and the undilated even degree gap for the explicit
`D = 23` polynomial input. -/
theorem degreeGaps_example23 :
    let P := X₂ ^ 3 + X₂ + 1
    let h := P.natDegree
    let G := edgePolynomial P
    (2 * h - (eulerDerivative G).natDegree, 2 * h + 1 - (evenNumerator G).natDegree) =
      (1, 7) := by
  dsimp only
  rw [edgePolynomial_example23]
  have hP : (X₂ ^ 3 + X₂ + 1).natDegree = 3 := by
    compute_degree
    all_goals norm_num
  have hL : eulerDerivative
      (X₂ ^ 6 + X₂ ^ 5 + X₂ ^ 4 + X₂ ^ 3 + X₂ ^ 2 + X₂ + 1) =
      X₂ ^ 5 + X₂ ^ 3 + X₂ := by
    rw [eulerDerivative_eq]
    simp only [derivative_add, derivative_one, derivative_X_pow, derivative_X]
    norm_num
    reduce_mod_char
    simp only [map_zero, map_one, zero_mul, one_mul, zero_add, add_zero]
    ring
  have hQ : evenNumerator
      (X₂ ^ 6 + X₂ ^ 5 + X₂ ^ 4 + X₂ ^ 3 + X₂ ^ 2 + X₂ + 1) =
      1 := by
    rw [evenNumerator_eq, hL]
    ring_mod_two
  rw [hP, hL, hQ]
  have hLdeg : (X₂ ^ 5 + X₂ ^ 3 + X₂).natDegree = 5 := by
    compute_degree
    all_goals norm_num
  have hQdeg : (1 : 𝔽₂[X]).natDegree = 0 := by
    compute_degree
    all_goals norm_num
  rw [hLdeg, hQdeg]

/-- The reciprocal gcd for the explicit input in the `D = 47` example. -/
theorem edgePolynomial_example47 :
    edgePolynomial (X₂ ^ 5 + X₂ ^ 4 + X₂ ^ 3 + X₂ ^ 2 + 1) =
    X₂ ^ 10 + X₂ ^ 6 + X₂ ^ 5 + X₂ ^ 4 + 1 := by
  have hP : (X₂ ^ 5 + X₂ ^ 4 + X₂ ^ 3 + X₂ ^ 2 + 1).natDegree = 5 := by
    compute_degree
    all_goals norm_num
  have hG :
      (X₂ ^ 10 + X₂ ^ 6 + X₂ ^ 5 + X₂ ^ 4 + 1).natDegree = 10 := by
    compute_degree
    all_goals norm_num
  have hV : clearedJPolynomial (X₂ ^ 5 + X₂ ^ 4 + X₂ ^ 3 + X₂ ^ 2 + 1) =
      X₂ ^ 20 + X₂ ^ 17 + X₂ ^ 16 + X₂ ^ 14 + X₂ ^ 11 + X₂ ^ 10 + X₂ ^ 6 +
      X₂ ^ 5 + X₂ ^ 4 + X₂ ^ 3 + X₂ ^ 2 + X₂ + 1 := by
    simp only [clearedJPolynomial_eq_sum, hP, Finset.sum_range_succ, Finset.sum_range_zero,
      coeff_add, coeff_X_pow, coeff_one]
    norm_num
    ring_mod_two
  have hR :
      reciprocalJPolynomial (X₂ ^ 5 + X₂ ^ 4 + X₂ ^ 3 + X₂ ^ 2 + 1) =
      X₂ ^ 20 + X₂ ^ 19 + X₂ ^ 18 + X₂ ^ 17 + X₂ ^ 16 + X₂ ^ 15 + X₂ ^ 14 +
      X₂ ^ 10 + X₂ ^ 9 + X₂ ^ 6 + X₂ ^ 4 + X₂ ^ 3 + 1 := by
    rw [reciprocalJPolynomial_eq_reflect, hP, hV]
    simp only [reflect_add, reflect_monomial, reflect_one, reflect_X₂]
    norm_num [revAt]
    ring
  refine edgePolynomial_eq_of_bezout
    (A := X₂ ^ 10 + X₂ ^ 7 + X₂ ^ 5 + X₂ ^ 3 + X₂ ^ 2 + X₂ + 1)
    (B := X₂ ^ 10 + X₂ ^ 9 + X₂ ^ 8 + X₂ ^ 7 + X₂ ^ 5 + X₂ ^ 3 + 1)
    (U := X₂ ^ 9 + X₂ ^ 6 + X₂ ^ 3 + X₂ ^ 2 + 1)
    (W := X₂ ^ 9 + X₂ ^ 8 + X₂ ^ 5 + X₂ ^ 4 + X₂ ^ 3 + X₂)
    (monic_of_coeff_natDegree_eq_one hP ?_) (monic_of_coeff_natDegree_eq_one hG ?_) ?_ ?_ ?_
  · norm_num [coeff_add, coeff_X_pow, coeff_X, coeff_one]
  · norm_num [coeff_add, coeff_X_pow, coeff_X, coeff_one]
  · rw [hV]
    ring_mod_two
  · rw [hR]
    ring_mod_two
  · ring_mod_two

/-- The odd degree gap and the undilated even degree gap for the explicit
`D = 47` polynomial input. -/
theorem degreeGaps_example47 :
    let P := X₂ ^ 5 + X₂ ^ 4 + X₂ ^ 3 + X₂ ^ 2 + 1
    let h := P.natDegree
    let G := edgePolynomial P
    (2 * h - (eulerDerivative G).natDegree, 2 * h + 1 - (evenNumerator G).natDegree) =
      (5, 1) := by
  dsimp only
  rw [edgePolynomial_example47]
  have hP : (X₂ ^ 5 + X₂ ^ 4 + X₂ ^ 3 + X₂ ^ 2 + 1).natDegree = 5 := by
    compute_degree
    all_goals norm_num
  have hL : eulerDerivative
      (X₂ ^ 10 + X₂ ^ 6 + X₂ ^ 5 + X₂ ^ 4 + 1) =
      X₂ ^ 5 := by
    rw [eulerDerivative_eq]
    simp only [derivative_add, derivative_one, derivative_X_pow]
    norm_num
    reduce_mod_char
    simp only [map_zero, map_one, zero_mul, one_mul, zero_add, add_zero]
    ring
  have hQ : evenNumerator
      (X₂ ^ 10 + X₂ ^ 6 + X₂ ^ 5 + X₂ ^ 4 + 1) =
      X₂ ^ 10 + X₂ ^ 4 + 1 := by
    rw [evenNumerator_eq, hL]
    ring_mod_two
  rw [hP, hL, hQ]
  have hLdeg : (X₂ ^ 5).natDegree = 5 := by
    compute_degree
    all_goals norm_num
  have hQdeg : (X₂ ^ 10 + X₂ ^ 4 + 1 : 𝔽₂[X]).natDegree = 10 := by
    compute_degree
    all_goals norm_num
  rw [hLdeg, hQdeg]

/-- The reciprocal gcd for the explicit input in the `D = 71` example. -/
theorem edgePolynomial_example71 :
    edgePolynomial (X₂ ^ 7 + X₂ ^ 6 + X₂ ^ 3 + X₂ + 1) =
    X₂ ^ 14 + X₂ ^ 13 + X₂ ^ 12 + X₂ ^ 11 + X₂ ^ 10 + X₂ ^ 8 + X₂ ^ 7 + X₂
    ^ 6 + X₂ ^ 4 + X₂ ^ 3 + X₂ ^ 2 + X₂ + 1 := by
  have hP : (X₂ ^ 7 + X₂ ^ 6 + X₂ ^ 3 + X₂ + 1).natDegree = 7 := by
    compute_degree
    all_goals norm_num
  have hG :
      (X₂ ^ 14 + X₂ ^ 13 + X₂ ^ 12 + X₂ ^ 11 + X₂ ^ 10 + X₂ ^ 8 + X₂ ^ 7 +
      X₂ ^ 6 + X₂ ^ 4 + X₂ ^ 3 + X₂ ^ 2 + X₂ + 1).natDegree = 14 := by
    compute_degree
    all_goals norm_num
  have hV : clearedJPolynomial (X₂ ^ 7 + X₂ ^ 6 + X₂ ^ 3 + X₂ + 1) =
      X₂ ^ 28 + X₂ ^ 25 + X₂ ^ 24 + X₂ ^ 20 + X₂ ^ 17 + X₂ ^ 10 + X₂ ^ 9 +
      X₂ ^ 7 + X₂ ^ 6 + X₂ + 1 := by
    simp only [clearedJPolynomial_eq_sum, hP, Finset.sum_range_succ, Finset.sum_range_zero,
      coeff_add, coeff_X_pow, coeff_X, coeff_one]
    norm_num
    ring_mod_two
  have hR :
      reciprocalJPolynomial (X₂ ^ 7 + X₂ ^ 6 + X₂ ^ 3 + X₂ + 1) =
      X₂ ^ 28 + X₂ ^ 27 + X₂ ^ 22 + X₂ ^ 21 + X₂ ^ 19 + X₂ ^ 18 + X₂ ^ 11 +
      X₂ ^ 8 + X₂ ^ 4 + X₂ ^ 3 + 1 := by
    rw [reciprocalJPolynomial_eq_reflect, hP, hV]
    simp only [reflect_add, reflect_monomial, reflect_one, reflect_X₂]
    norm_num [revAt]
    ring
  refine edgePolynomial_eq_of_bezout
    (A := X₂ ^ 14 + X₂ ^ 13 + X₂ ^ 11 + X₂ ^ 7 + X₂ ^ 5 + X₂ ^ 2 + 1)
    (B := X₂ ^ 14 + X₂ ^ 12 + X₂ ^ 9 + X₂ ^ 7 + X₂ ^ 3 + X₂ + 1)
    (U := X₂ ^ 13 + X₂ ^ 8 + X₂ ^ 7 + X₂ ^ 6 + X₂ ^ 5 + X₂ ^ 4 + X₂ ^ 2 +
          X₂ + 1)
    (W := X₂ ^ 13 + X₂ ^ 12 + X₂ ^ 11 + X₂ ^ 9 + X₂ ^ 6 + X₂ ^ 4 + X₂ ^ 2 +
          X₂)
    (monic_of_coeff_natDegree_eq_one hP ?_) (monic_of_coeff_natDegree_eq_one hG ?_) ?_ ?_ ?_
  · norm_num [coeff_add, coeff_X_pow, coeff_X, coeff_one]
  · norm_num [coeff_add, coeff_X_pow, coeff_X, coeff_one]
  · rw [hV]
    ring_mod_two
  · rw [hR]
    ring_mod_two
  · ring_mod_two

/-- The odd degree gap and the undilated even degree gap for the explicit
`D = 71` polynomial input. -/
theorem degreeGaps_example71 :
    let P := X₂ ^ 7 + X₂ ^ 6 + X₂ ^ 3 + X₂ + 1
    let h := P.natDegree
    let G := edgePolynomial P
    (2 * h - (eulerDerivative G).natDegree, 2 * h + 1 - (evenNumerator G).natDegree) =
      (1, 5) := by
  dsimp only
  rw [edgePolynomial_example71]
  have hP : (X₂ ^ 7 + X₂ ^ 6 + X₂ ^ 3 + X₂ + 1).natDegree = 7 := by
    compute_degree
    all_goals norm_num
  have hL : eulerDerivative
      (X₂ ^ 14 + X₂ ^ 13 + X₂ ^ 12 + X₂ ^ 11 + X₂ ^ 10 + X₂ ^ 8 + X₂ ^ 7 +
      X₂ ^ 6 + X₂ ^ 4 + X₂ ^ 3 + X₂ ^ 2 + X₂ + 1) =
      X₂ ^ 13 + X₂ ^ 11 + X₂ ^ 7 + X₂ ^ 3 + X₂ := by
    rw [eulerDerivative_eq]
    simp only [derivative_add, derivative_one, derivative_X_pow, derivative_X]
    norm_num
    reduce_mod_char
    simp only [map_zero, map_one, zero_mul, one_mul, zero_add, add_zero]
    ring
  have hQ : evenNumerator
      (X₂ ^ 14 + X₂ ^ 13 + X₂ ^ 12 + X₂ ^ 11 + X₂ ^ 10 + X₂ ^ 8 + X₂ ^ 7 +
      X₂ ^ 6 + X₂ ^ 4 + X₂ ^ 3 + X₂ ^ 2 + X₂ + 1) =
      X₂ ^ 10 + X₂ ^ 6 + 1 := by
    rw [evenNumerator_eq, hL]
    ring_mod_two
  rw [hP, hL, hQ]
  have hLdeg : (X₂ ^ 13 + X₂ ^ 11 + X₂ ^ 7 + X₂ ^ 3 + X₂).natDegree = 13 := by
    compute_degree
    all_goals norm_num
  have hQdeg : (X₂ ^ 10 + X₂ ^ 6 + 1 : 𝔽₂[X]).natDegree = 10 := by
    compute_degree
    all_goals norm_num
  rw [hLdeg, hQdeg]

/-- The reciprocal gcd for the explicit input in the `D = 95` example. -/
theorem edgePolynomial_example95 :
    edgePolynomial (X₂ ^ 8 + X₂ ^ 5 + X₂ ^ 4 + X₂ ^ 3 + X₂ ^ 2 + X₂ + 1) =
    X₂ ^ 16 + X₂ ^ 15 + X₂ ^ 14 + X₂ ^ 13 + X₂ ^ 12 + X₂ ^ 8 + X₂ ^ 4 + X₂
    ^ 3 + X₂ ^ 2 + X₂ + 1 := by
  have hP : (X₂ ^ 8 + X₂ ^ 5 + X₂ ^ 4 + X₂ ^ 3 + X₂ ^ 2 + X₂ + 1).natDegree = 8 := by
    compute_degree
    all_goals norm_num
  have hG :
      (X₂ ^ 16 + X₂ ^ 15 + X₂ ^ 14 + X₂ ^ 13 + X₂ ^ 12 + X₂ ^ 8 + X₂ ^ 4 +
      X₂ ^ 3 + X₂ ^ 2 + X₂ + 1).natDegree = 16 := by
    compute_degree
    all_goals norm_num
  have hV : clearedJPolynomial (X₂ ^ 8 + X₂ ^ 5 + X₂ ^ 4 + X₂ ^ 3 + X₂ ^ 2 + X₂ + 1) =
      X₂ ^ 32 + X₂ ^ 23 + X₂ ^ 20 + X₂ ^ 19 + X₂ ^ 17 + X₂ ^ 14 + X₂ ^ 13 +
      X₂ ^ 11 + X₂ ^ 9 + X₂ ^ 8 + X₂ ^ 6 + X₂ ^ 5 + X₂ ^ 4 + X₂ ^ 3 + 1 := by
    simp only [clearedJPolynomial_eq_sum, hP, Finset.sum_range_succ, Finset.sum_range_zero,
      coeff_add, coeff_X_pow, coeff_X, coeff_one]
    norm_num
    ring_mod_two
  have hR :
      reciprocalJPolynomial (X₂ ^ 8 + X₂ ^ 5 + X₂ ^ 4 + X₂ ^ 3 + X₂ ^ 2 + X₂ + 1) =
      X₂ ^ 32 + X₂ ^ 29 + X₂ ^ 28 + X₂ ^ 27 + X₂ ^ 26 + X₂ ^ 24 + X₂ ^ 23 +
      X₂ ^ 21 + X₂ ^ 19 + X₂ ^ 18 + X₂ ^ 15 + X₂ ^ 13 + X₂ ^ 12 + X₂ ^ 9 +
      1 := by
    rw [reciprocalJPolynomial_eq_reflect, hP, hV]
    simp only [reflect_add, reflect_monomial, reflect_one]
    norm_num [revAt]
    ring
  refine edgePolynomial_eq_of_bezout
    (A := X₂ ^ 16 + X₂ ^ 15 + X₂ ^ 11 + X₂ ^ 10 + X₂ ^ 8 + X₂ ^ 7 + X₂ ^ 6
          + X₂ ^ 5 + X₂ ^ 3 + X₂ + 1)
    (B := X₂ ^ 16 + X₂ ^ 15 + X₂ ^ 13 + X₂ ^ 11 + X₂ ^ 10 + X₂ ^ 9 + X₂ ^ 8
          + X₂ ^ 6 + X₂ ^ 5 + X₂ + 1)
    (U := X₂ ^ 15 + X₂ ^ 14 + X₂ ^ 13 + X₂ ^ 12 + X₂ ^ 11 + X₂ ^ 10 + X₂ ^
          9 + X₂ ^ 8 + X₂ ^ 4 + X₂ ^ 2 + X₂)
    (W := X₂ ^ 15 + X₂ ^ 14 + X₂ ^ 13 + X₂ ^ 11 + X₂ ^ 7 + X₂ ^ 4 + X₂ ^ 3
          + 1)
    (monic_of_coeff_natDegree_eq_one hP ?_) (monic_of_coeff_natDegree_eq_one hG ?_) ?_ ?_ ?_
  · norm_num [coeff_add, coeff_X_pow, coeff_X, coeff_one]
  · norm_num [coeff_add, coeff_X_pow, coeff_X, coeff_one]
  · rw [hV]
    ring_mod_two
  · rw [hR]
    ring_mod_two
  · ring_mod_two

private theorem eulerDerivative_literal95 : eulerDerivative
      (X₂ ^ 16 + X₂ ^ 15 + X₂ ^ 14 + X₂ ^ 13 + X₂ ^ 12 + X₂ ^ 8 + X₂ ^ 4 +
      X₂ ^ 3 + X₂ ^ 2 + X₂ + 1) =
      X₂ ^ 15 + X₂ ^ 13 + X₂ ^ 3 + X₂ := by
  rw [eulerDerivative_eq]
  simp only [derivative_add, derivative_one, derivative_X_pow, derivative_X]
  norm_num
  reduce_mod_char
  simp only [map_zero, map_one, zero_mul, one_mul, zero_add, add_zero]
  ring

private theorem evenNumerator_literal95 : evenNumerator
      (X₂ ^ 16 + X₂ ^ 15 + X₂ ^ 14 + X₂ ^ 13 + X₂ ^ 12 + X₂ ^ 8 + X₂ ^ 4 +
      X₂ ^ 3 + X₂ ^ 2 + X₂ + 1) =
      X₂ ^ 12 + X₂ ^ 8 + 1 := by
  rw [evenNumerator_eq, eulerDerivative_literal95]
  ring_mod_two

/-- Numerator and denominator of the undilated even quotient for the
explicit `D = 95` input. -/
theorem evenRationalPolynomials_example95 :
    let P := X₂ ^ 8 + X₂ ^ 5 + X₂ ^ 4 + X₂ ^ 3 + X₂ ^ 2 + X₂ + 1
    let G := edgePolynomial P
    evenNumerator G = X₂ ^ 12 + X₂ ^ 8 + 1 ∧
      (X₂ + 1) * G = X₂ ^ 17 + X₂ ^ 12 + X₂ ^ 9 + X₂ ^ 8 + X₂ ^ 5 + 1 := by
  dsimp only
  rw [edgePolynomial_example95]
  exact ⟨evenNumerator_literal95, by ring_mod_two⟩

/-- The odd degree gap and the undilated even degree gap for the explicit
`D = 95` polynomial input. -/
theorem degreeGaps_example95 :
    let P := X₂ ^ 8 + X₂ ^ 5 + X₂ ^ 4 + X₂ ^ 3 + X₂ ^ 2 + X₂ + 1
    let h := P.natDegree
    let G := edgePolynomial P
    (2 * h - (eulerDerivative G).natDegree, 2 * h + 1 - (evenNumerator G).natDegree) =
      (1, 5) := by
  dsimp only
  rw [edgePolynomial_example95]
  have hP : (X₂ ^ 8 + X₂ ^ 5 + X₂ ^ 4 + X₂ ^ 3 + X₂ ^ 2 + X₂ + 1).natDegree = 8 := by
    compute_degree
    all_goals norm_num
  rw [hP, eulerDerivative_literal95, evenNumerator_literal95]
  have hLdeg : (X₂ ^ 15 + X₂ ^ 13 + X₂ ^ 3 + X₂).natDegree = 15 := by
    compute_degree
    all_goals norm_num
  have hQdeg : (X₂ ^ 12 + X₂ ^ 8 + 1 : 𝔽₂[X]).natDegree = 12 := by
    compute_degree
    all_goals norm_num
  rw [hLdeg, hQdeg]

/-- The finite rational calculation for the degree-five collision in the `D = 95`
example. Here `u` is the stated truncation of the inverse parameter. All identities
hold in any ring of characteristic two with `q^14 = 0`, in particular in a
formal-series quotient by the ideal generated by `q^14`. The two unit
denominators determine their quotients uniquely. -/
theorem collision_truncation_example95 {R : Type*} [CommRing R] [CharP R 2]
    {q : R} (hq : q ^ 14 = 0) :
    let u := q + q ^ 5 + q ^ 9 + q ^ 13
    let b := 1 + u ^ 5 + u ^ 8 + u ^ 9 + u ^ 12 + u ^ 17
    let c := 1 + q ^ 5
    IsUnit b ∧ IsUnit c ∧
      b * (q ^ 5 + q ^ 10 + q ^ 13) = u ^ 5 + u ^ 9 + u ^ 17 ∧
      c * (q ^ 5 + q ^ 10) = q ^ 5 ∧
      (q ^ 5 + q ^ 10 + q ^ 13) + (q ^ 5 + q ^ 10) = q ^ 13 := by
  have hpow {n : ℕ} (hn : 14 ≤ n) : q ^ n = 0 := by
    rw [← Nat.add_sub_of_le hn, pow_add, hq, zero_mul]
  let u := q + q ^ 5 + q ^ 9 + q ^ 13
  have hu₂ : u ^ 2 = q ^ 2 + q ^ 10 := by
    dsimp only [u]
    ring_nf
    reduce_mod_char!
    simp (disch := decide) only [hpow, add_zero]
  have hu₄ : u ^ 4 = q ^ 4 := by
    rw [show u ^ 4 = (u ^ 2) ^ 2 by ring, hu₂]
    ring_nf
    reduce_mod_char!
    simp (disch := decide) only [hpow, add_zero]
  have hu₅ : u ^ 5 = q ^ 5 + q ^ 9 + q ^ 13 := by
    rw [pow_succ, hu₄]
    dsimp only [u]
    ring_nf
    simp (disch := decide) only [hpow, add_zero]
  have hu₈ : u ^ 8 = q ^ 8 := by
    rw [show u ^ 8 = (u ^ 4) ^ 2 by ring, hu₄]
    ring
  have hu₉ : u ^ 9 = q ^ 9 + q ^ 13 := by
    rw [pow_succ, hu₈]
    dsimp only [u]
    ring_nf
    simp (disch := decide) only [hpow, add_zero]
  have hu₁₂ : u ^ 12 = q ^ 12 := by
    rw [show u ^ 12 = u ^ 8 * u ^ 4 by ring, hu₈, hu₄]
    ring
  have hu₁₇ : u ^ 17 = 0 := by
    rw [show u ^ 17 = u ^ 12 * u ^ 5 by ring, hu₁₂, hu₅]
    ring_nf
    simp (disch := decide) only [hpow, zero_add]
  change IsUnit (1 + u ^ 5 + u ^ 8 + u ^ 9 + u ^ 12 + u ^ 17) ∧ _
  rw [hu₅, hu₈, hu₉, hu₁₂, hu₁₇]
  have hb : 1 + (q ^ 5 + q ^ 9 + q ^ 13) + q ^ 8 + (q ^ 9 + q ^ 13) + q ^ 12 + 0 =
      1 + q ^ 5 + q ^ 8 + q ^ 12 := by
    try ring_nf
    reduce_mod_char!
  have hn : q ^ 5 + q ^ 9 + q ^ 13 + (q ^ 9 + q ^ 13) + 0 = q ^ 5 := by
    try ring_nf
    reduce_mod_char!
  rw [hb, hn]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply IsUnit.of_mul_eq_one (1 + q ^ 5 + q ^ 8 + q ^ 10 + q ^ 12)
    ring_nf
    reduce_mod_char!
    simp (disch := decide) only [hpow, add_zero]
  · apply IsUnit.of_mul_eq_one (1 + q ^ 5 + q ^ 10)
    ring_nf
    reduce_mod_char!
    simp (disch := decide) only [hpow, add_zero]
  · ring_nf
    simp (disch := decide) only [hpow, add_zero]
    reduce_mod_char!
  · ring_nf
    simp (disch := decide) only [hpow, add_zero]
    reduce_mod_char!
  · try ring_nf
    reduce_mod_char!

end NewmanParity
