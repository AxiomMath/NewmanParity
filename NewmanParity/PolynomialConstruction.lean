module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.FieldSimp

/-!
# The polynomial construction

The formula for `V` clears the denominator in the substitution
`P ↦ X^deg(P) P((X+1)^4/X)` over `ZMod 2`. Its reciprocal uses the width
`4 * P.natDegree`; the common divisor of the two polynomials is normalized.
-/

public section

namespace NewmanParity

open Polynomial
open scoped BigOperators

/-- The polynomial obtained by clearing the denominator of `P((X+1)^4/X)`. -/
noncomputable def clearedJPolynomial (P : (ZMod 2)[X]) : (ZMod 2)[X] :=
  ∑ i ∈ Finset.range (P.natDegree + 1),
    C (P.coeff i) * X ^ (P.natDegree - i) * (X + 1) ^ (4 * i)

theorem clearedJPolynomial_eq_sum (P : (ZMod 2)[X]) :
    clearedJPolynomial P = ∑ i ∈ Finset.range (P.natDegree + 1),
      C (P.coeff i) * X ^ (P.natDegree - i) * (X + 1) ^ (4 * i) := by rw [clearedJPolynomial]

/-- The reciprocal taken with width four times the degree of the input. -/
noncomputable def reciprocalJPolynomial (P : (ZMod 2)[X]) : (ZMod 2)[X] :=
  (clearedJPolynomial P).reflect (4 * P.natDegree)

theorem reciprocalJPolynomial_eq_reflect (P : (ZMod 2)[X]) :
    reciprocalJPolynomial P = (clearedJPolynomial P).reflect (4 * P.natDegree) := by
  rw [reciprocalJPolynomial]

/-- The normalized greatest common divisor of `V` and its reciprocal. -/
noncomputable def edgePolynomial (P : (ZMod 2)[X]) : (ZMod 2)[X] :=
  normalize (EuclideanDomain.gcd (clearedJPolynomial P) (reciprocalJPolynomial P))

private theorem natDegree_clearingTerm_le (P : (ZMod 2)[X]) (i : ℕ) :
    (C (P.coeff i) * X ^ (P.natDegree - i) * (X + 1) ^ (4 * i)).natDegree ≤
      P.natDegree - i + 4 * i := by
  have hlinear : ((X : (ZMod 2)[X]) + 1).natDegree = 1 := by
    simpa only [map_one] using natDegree_X_add_C (1 : ZMod 2)
  have hfirst := natDegree_mul_le (p := C (P.coeff i)) (q := X ^ (P.natDegree - i))
  rw [natDegree_C, natDegree_X_pow, zero_add] at hfirst
  refine natDegree_mul_le_of_le hfirst ?_
  have hpow := natDegree_pow_le (p := (X : (ZMod 2)[X]) + 1) (n := 4 * i)
  rw [hlinear, mul_one] at hpow
  exact hpow

/-- The cleared polynomial of a monic input has the asserted top coefficient. -/
theorem coeff_clearedJPolynomial_top {P : (ZMod 2)[X]} (hP : P.Monic) :
    (clearedJPolynomial P).coeff (4 * P.natDegree) = 1 := by
  rw [clearedJPolynomial, Finset.sum_range_succ, coeff_add, finsetSum_coeff]
  have hsum : (∑ i ∈ Finset.range P.natDegree,
      (C (P.coeff i) * X ^ (P.natDegree - i) * (X + 1) ^ (4 * i)).coeff
        (4 * P.natDegree)) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hip := Finset.mem_range.mp hi
    apply coeff_eq_zero_of_natDegree_lt
    have hbound := natDegree_clearingTerm_le P i
    omega
  rw [hsum, zero_add]
  change P.coeff P.natDegree = 1 at hP
  simp only [hP, map_one, Nat.sub_self, pow_zero, mul_one, one_mul]
  have hm : ((X : (ZMod 2)[X]) + 1).Monic := by
    simpa only [map_one] using monic_X_add_C (1 : ZMod 2)
  have htop : (((X : (ZMod 2)[X]) + 1) ^ (4 * P.natDegree)).natDegree =
      4 * P.natDegree := by
    rw [natDegree_pow, show ((X : (ZMod 2)[X]) + 1).natDegree = 1 by
      simpa only [map_one] using natDegree_X_add_C (1 : ZMod 2), mul_one]
  exact (congrArg (((X : (ZMod 2)[X]) + 1) ^ (4 * P.natDegree)).coeff htop.symm).trans
    (hm.pow _)

/-- For a monic input of degree `h`, the cleared polynomial has degree `4h`. -/
theorem natDegree_clearedJPolynomial {P : (ZMod 2)[X]} (hP : P.Monic) :
    (clearedJPolynomial P).natDegree = 4 * P.natDegree := by
  apply natDegree_eq_of_le_of_coeff_ne_zero _
    (by rw [coeff_clearedJPolynomial_top hP]; exact one_ne_zero)
  unfold clearedJPolynomial
  apply natDegree_sum_le_of_forall_le
  intro i hi
  have hle := Finset.mem_range.mp hi
  have hbound := natDegree_clearingTerm_le P i
  omega

/-- Clearing the denominator preserves monicity. -/
theorem monic_clearedJPolynomial {P : (ZMod 2)[X]} (hP : P.Monic) :
    (clearedJPolynomial P).Monic := by
  rw [Monic, leadingCoeff, natDegree_clearedJPolynomial hP, coeff_clearedJPolynomial_top hP]

/-- The only summand of `V` contributing to its constant term is the highest
coefficient of the input. -/
theorem eval_zero_clearedJPolynomial {P : (ZMod 2)[X]} (hP : P.Monic) :
    (clearedJPolynomial P).eval 0 = 1 := by
  rw [clearedJPolynomial, Finset.sum_range_succ, eval_add, eval_finsetSum]
  have hsum : (∑ i ∈ Finset.range P.natDegree,
      (C (P.coeff i) * X ^ (P.natDegree - i) * (X + 1) ^ (4 * i)).eval 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp [zero_pow (Nat.sub_pos_of_lt (Finset.mem_range.mp hi)).ne']
  rw [hsum, zero_add]
  change P.coeff P.natDegree = 1 at hP
  simp [hP]

/-- With a monic input, the reciprocal width is the actual degree of `V`. -/
theorem reciprocalJPolynomial_eq_reverse {P : (ZMod 2)[X]} (hP : P.Monic) :
    reciprocalJPolynomial P = (clearedJPolynomial P).reverse := by
  rw [reciprocalJPolynomial, reverse, natDegree_clearedJPolynomial hP]

/-- The gcd is monic for every monic input polynomial. -/
theorem monic_edgePolynomial {P : (ZMod 2)[X]} (hP : P.Monic) : (edgePolynomial P).Monic := by
  apply monic_normalize
  intro hz
  have hdiv := EuclideanDomain.gcd_dvd_left (clearedJPolynomial P) (reciprocalJPolynomial P)
  rw [hz, zero_dvd_iff] at hdiv
  exact (monic_clearedJPolynomial hP).ne_zero hdiv

/-- The normalized gcd divides the cleared polynomial. -/
theorem edgePolynomial_dvd_clearedJPolynomial (P : (ZMod 2)[X]) :
    edgePolynomial P ∣ clearedJPolynomial P := by
  rw [edgePolynomial, normalize_dvd_iff]
  exact EuclideanDomain.gcd_dvd_left _ _

/-- The normalized gcd divides the reciprocal of the cleared polynomial. -/
theorem edgePolynomial_dvd_reciprocalJPolynomial (P : (ZMod 2)[X]) :
    edgePolynomial P ∣ reciprocalJPolynomial P := by
  rw [edgePolynomial, normalize_dvd_iff]
  exact EuclideanDomain.gcd_dvd_right _ _

/-- Any common divisor divides the normalized gcd. -/
theorem dvd_edgePolynomial {P A : (ZMod 2)[X]} (hV : A ∣ clearedJPolynomial P)
    (hR : A ∣ reciprocalJPolynomial P) : A ∣ edgePolynomial P := by
  rw [edgePolynomial, dvd_normalize_iff]
  exact EuclideanDomain.dvd_gcd hV hR

private theorem eq_one_of_ne_zero_f₂ {x : ZMod 2} (hx : x ≠ 0) : x = 1 :=
  (by decide : ∀ x : ZMod 2, x ≠ 0 → x = 1) x hx

private theorem eval_ne_zero_of_dvd {A B : (ZMod 2)[X]} {x : ZMod 2}
    (hd : A ∣ B) (hB : B.eval x ≠ 0) : A.eval x ≠ 0 := by
  obtain ⟨C, rfl⟩ := hd
  rw [eval_mul] at hB
  exact left_ne_zero_of_mul hB

/-- The edge polynomial has nonzero constant term, hence constant term `1`. -/
theorem eval_zero_edgePolynomial {P : (ZMod 2)[X]} (hP : P.Monic) :
    (edgePolynomial P).eval 0 = 1 :=
  eq_one_of_ne_zero_f₂ <| eval_ne_zero_of_dvd (edgePolynomial_dvd_clearedJPolynomial P) <| by
    rw [eval_zero_clearedJPolynomial hP]
    exact one_ne_zero

/-- Evaluating the cleared polynomial at `1` recovers the input's constant coefficient. -/
theorem eval_one_clearedJPolynomial (P : (ZMod 2)[X]) :
    (clearedJPolynomial P).eval 1 = P.eval 0 := by
  rw [clearedJPolynomial, eval_finsetSum, ← coeff_zero_eq_eval_zero]
  have hsum : (1 + 1 : ZMod 2) = 0 := by decide
  simp only [eval_mul, eval_C, eval_pow, eval_X, eval_add, eval_one, one_pow, mul_one, hsum]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i _ hi
    rw [zero_pow (by omega : 4 * i ≠ 0), mul_zero]
  · intro hi
    exact (hi (Finset.mem_range.mpr (Nat.zero_lt_succ _))).elim

/-- A nonzero constant term of the input excludes `1` as a root of the edge polynomial. -/
theorem eval_one_edgePolynomial {P : (ZMod 2)[X]} (hP : P.eval 0 ≠ 0) :
    (edgePolynomial P).eval 1 = 1 :=
  eq_one_of_ne_zero_f₂ <| eval_ne_zero_of_dvd (edgePolynomial_dvd_clearedJPolynomial P) <| by
    rwa [eval_one_clearedJPolynomial]

private theorem reverse_reverse_of_coeff_zero_ne_zero {A : (ZMod 2)[X]}
    (hA : A.coeff 0 ≠ 0) : A.reverse.reverse = A := by
  have htrail : A.natTrailingDegree = 0 := (natTrailingDegree_eq_zero).mpr (Or.inr hA)
  change A.reverse.reflect A.reverse.natDegree = A
  rw [reverse_natDegree, htrail, Nat.sub_zero]
  exact reflect_reflect

private theorem reverse_dvd_reverse {A B : (ZMod 2)[X]} (h : A ∣ B) : A.reverse ∣ B.reverse := by
  obtain ⟨C, rfl⟩ := h
  rw [reverse_mul_of_domain]
  exact dvd_mul_right _ _

/-- The edge polynomial is reciprocal for any monic input, whether or not that input
comes from a class polynomial. -/
theorem reverse_edgePolynomial {P : (ZMod 2)[X]} (hP : P.Monic) :
    (edgePolynomial P).reverse = edgePolynomial P := by
  have hV := edgePolynomial_dvd_clearedJPolynomial P
  have hR := edgePolynomial_dvd_reciprocalJPolynomial P
  have hV₀ : (clearedJPolynomial P).coeff 0 ≠ 0 := by
    rw [coeff_zero_eq_eval_zero, eval_zero_clearedJPolynomial hP]
    exact one_ne_zero
  have hrev := reciprocalJPolynomial_eq_reverse hP
  have hreverse : (edgePolynomial P).reverse ∣ edgePolynomial P := by
    apply dvd_edgePolynomial
    · have h := reverse_dvd_reverse hR
      rwa [hrev, reverse_reverse_of_coeff_zero_ne_zero hV₀] at h
    · rw [hrev]
      exact reverse_dvd_reverse hV
  have hG₀ : (edgePolynomial P).coeff 0 = 1 := by
    rw [coeff_zero_eq_eval_zero, eval_zero_edgePolynomial hP]
  have htrail : (edgePolynomial P).natTrailingDegree = 0 :=
    natTrailingDegree_eq_zero.mpr (Or.inr (hG₀.trans_ne one_ne_zero))
  have hmonic : (edgePolynomial P).reverse.Monic := by
    rw [Monic, reverse_leadingCoeff, trailingCoeff, htrail, hG₀]
  have hdeg : (edgePolynomial P).reverse.natDegree = (edgePolynomial P).natDegree := by
    rw [reverse_natDegree, htrail, Nat.sub_zero]
  exact (eq_of_monic_of_dvd_of_natDegree_le hmonic (monic_edgePolynomial hP) hreverse hdeg.ge).symm

/-- At a nonzero argument, evaluating the cleared polynomial gives the rational
substitution multiplied by the denominator-clearing power. -/
theorem eval₂_clearedJPolynomial {K : Type*} [Field K] (f : ZMod 2 →+* K)
    {x : K} (hx : x ≠ 0) (P : (ZMod 2)[X]) :
    (clearedJPolynomial P).eval₂ f x = x ^ P.natDegree * P.eval₂ f ((x + 1) ^ 4 / x) := by
  rw [clearedJPolynomial_eq_sum, eval₂_finsetSum, eval₂_eq_sum_range, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ P.natDegree := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  simp only [eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, eval₂_add, eval₂_one, div_pow, ← pow_mul]
  conv_rhs => rw [← Nat.sub_add_cancel hi', pow_add]
  field_simp

/-- The normalized gcd has precisely the common roots of the two input polynomials. -/
theorem eval₂_edgePolynomial_eq_zero_iff {K : Type*} [Field K] (f : ZMod 2 →+* K)
    (x : K) (P : (ZMod 2)[X]) : (edgePolynomial P).eval₂ f x = 0 ↔
    (clearedJPolynomial P).eval₂ f x = 0 ∧ (reciprocalJPolynomial P).eval₂ f x = 0 := by
  let g := EuclideanDomain.gcd (clearedJPolynomial P) (reciprocalJPolynomial P)
  have hd₁ : normalize g ∣ g := normalize_dvd_iff.mpr dvd_rfl
  have hd₂ : g ∣ normalize g := dvd_normalize_iff.mpr dvd_rfl
  change (normalize g).eval₂ f x = 0 ↔ _
  exact (⟨eval₂_eq_zero_of_dvd_of_eval₂_eq_zero f x hd₁,
    eval₂_eq_zero_of_dvd_of_eval₂_eq_zero f x hd₂⟩ :
    (normalize g).eval₂ f x = 0 ↔ g.eval₂ f x = 0).trans root_gcd_iff_root_left_right

/-- Away from the pole at `0`, membership in the root set of the gcd is
exactly vanishing under both rational substitutions. -/
theorem eval₂_edgePolynomial_eq_zero_iff_of_ne_zero {K : Type*} [Field K]
    (f : ZMod 2 →+* K) {x : K} (hx : x ≠ 0) {P : (ZMod 2)[X]} (hP : P.Monic) :
    (edgePolynomial P).eval₂ f x = 0 ↔
      P.eval₂ f ((x + 1) ^ 4 / x) = 0 ∧ P.eval₂ f ((x + 1) ^ 4 / x ^ 3) = 0 := by
  rw [eval₂_edgePolynomial_eq_zero_iff, eval₂_clearedJPolynomial f hx,
    mul_eq_zero, or_iff_right (pow_ne_zero _ hx)]
  let : Invertible x⁻¹ := invertibleOfNonzero (inv_ne_zero hx)
  have hw := eval₂_reflect_eq_zero_iff f x⁻¹ (4 * P.natDegree) (clearedJPolynomial P)
    (natDegree_clearedJPolynomial hP).le
  simp only [invOf_eq_inv, inv_inv, ← reciprocalJPolynomial_eq_reflect] at hw
  rw [hw, eval₂_clearedJPolynomial f (inv_ne_zero hx), mul_eq_zero,
    or_iff_right (pow_ne_zero _ (inv_ne_zero hx))]
  have heq : (x⁻¹ + 1) ^ 4 / x⁻¹ = (x + 1) ^ 4 / x ^ 3 := by
    field_simp
    rw [add_comm (1 : K)]
  rw [heq]

end NewmanParity
