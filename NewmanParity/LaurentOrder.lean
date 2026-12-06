module

public import Mathlib.RingTheory.LaurentSeries
public import NewmanParity.FirstOccurrence
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Degrees and Laurent-series orders

At a Laurent series with a simple pole, the term of highest polynomial degree
has strictly smaller order than all other terms. Thus the order of a quotient
of evaluated nonzero polynomials is the denominator degree minus the numerator degree.
-/

public section

namespace NewmanParity

open Polynomial
open scoped BigOperators

private theorem le_orderTop_sum {K ι : Type*} [Field K] (s : Finset ι)
    (f : ι → LaurentSeries K) (b : WithTop ℤ) (hb : ∀ i ∈ s, b ≤ (f i).orderTop) :
    b ≤ (∑ i ∈ s, f i).orderTop := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (le_min (hb a (Finset.mem_insert_self _ _))
      (ih (fun i hi ↦ hb i (Finset.mem_insert_of_mem hi)))).trans
        HahnSeries.min_orderTop_le_orderTop_add

private theorem orderTop_pow_of_orderTop_eq_neg_one {K : Type*} [Field K]
    {t : LaurentSeries K} (ht : t.orderTop = ((-1 : ℤ) : WithTop ℤ)) (n : ℕ) :
    (t ^ n).orderTop = ((-(n : ℤ) : ℤ) : WithTop ℤ) := by
  induction n with
  | zero => simp [HahnSeries.orderTop_one]
  | succ n ih =>
    rw [pow_succ, HahnSeries.orderTop_mul, ih, ht, ← WithTop.coe_add]
    congr 1
    omega

private theorem orderTop_const_mul_pow_of_ne_zero {K : Type*} [Field K]
    {t : LaurentSeries K} (ht : t.orderTop = ((-1 : ℤ) : WithTop ℤ))
    {c : K} (hc : c ≠ 0) (i : ℕ) :
    (HahnSeries.C c * t ^ i).orderTop = ((-(i : ℤ) : ℤ) : WithTop ℤ) := by
  rw [HahnSeries.orderTop_mul, orderTop_pow_of_orderTop_eq_neg_one ht]
  rw [HahnSeries.C_apply, HahnSeries.orderTop_single hc]
  simp

/-- Evaluating a nonzero polynomial at a Laurent series of order `-1` has
order equal to the negative of its polynomial degree. -/
theorem orderTop_eval₂_of_orderTop_eq_neg_one {K : Type*} [Field K]
    {t : LaurentSeries K} (ht : t.orderTop = ((-1 : ℤ) : WithTop ℤ))
    {P : K[X]} (hP : P ≠ 0) :
    (P.eval₂ HahnSeries.C t).orderTop = ((-(P.natDegree : ℤ) : ℤ) : WithTop ℤ) := by
  rw [eval₂_eq_sum_range,
    Finset.sum_range_succ]
  have hlead := orderTop_const_mul_pow_of_ne_zero ht (leadingCoeff_ne_zero.mpr hP) P.natDegree
  change (HahnSeries.C (P.coeff P.natDegree) * t ^ P.natDegree).orderTop = _ at hlead
  rw [HahnSeries.orderTop_add_eq_right, hlead]
  rw [hlead]
  refine lt_of_lt_of_le (b := (((1 : ℤ) - P.natDegree : ℤ) : WithTop ℤ))
    (WithTop.coe_lt_coe.mpr (by omega)) ?_
  apply le_orderTop_sum
  intro i hi
  by_cases hcoeff : P.coeff i = 0
  · simp [hcoeff]
  · rw [orderTop_const_mul_pow_of_ne_zero ht hcoeff]
    apply WithTop.coe_le_coe.mpr
    have := Finset.mem_range.mp hi
    omega

/-- Nonzero polynomials remain nonzero on evaluation at a simple pole. -/
theorem eval₂_ne_zero_of_orderTop_eq_neg_one {K : Type*} [Field K]
    {t : LaurentSeries K} (ht : t.orderTop = ((-1 : ℤ) : WithTop ℤ))
    {P : K[X]} (hP : P ≠ 0) : P.eval₂ HahnSeries.C t ≠ 0 := by
  intro hzero
  have hord := orderTop_eval₂_of_orderTop_eq_neg_one ht hP
  exact WithTop.coe_ne_top (hord.symm.trans (HahnSeries.orderTop_eq_top.mpr hzero))

/-- For nonzero polynomials evaluated at a simple pole, the order of their
quotient is the signed difference of their degrees. -/
theorem orderTop_eval₂_div_of_orderTop_eq_neg_one {K : Type*} [Field K]
    {t : LaurentSeries K} (ht : t.orderTop = ((-1 : ℤ) : WithTop ℤ))
    {A B : K[X]} (hA : A ≠ 0) (hB : B ≠ 0) :
    (A.eval₂ HahnSeries.C t / B.eval₂ HahnSeries.C t).orderTop =
      (((B.natDegree : ℤ) - A.natDegree : ℤ) : WithTop ℤ) := by
  let a : LaurentSeries K := A.eval₂ HahnSeries.C t
  let b : LaurentSeries K := B.eval₂ HahnSeries.C t
  have ha := orderTop_eval₂_of_orderTop_eq_neg_one ht hA
  have hb := orderTop_eval₂_of_orderTop_eq_neg_one ht hB
  change a.orderTop = _ at ha
  change b.orderTop = _ at hb
  have hane : a ≠ 0 := eval₂_ne_zero_of_orderTop_eq_neg_one ht hA
  have hbne : b ≠ 0 := eval₂_ne_zero_of_orderTop_eq_neg_one ht hB
  have hqne : a / b ≠ 0 := div_ne_zero hane hbne
  have hsum := HahnSeries.order_mul hqne hbne
  rw [div_mul_cancel₀ _ hbne] at hsum
  have ha' := WithTop.coe_injective ((HahnSeries.order_eq_orderTop_of_ne_zero hane).trans ha)
  have hb' := WithTop.coe_injective ((HahnSeries.order_eq_orderTop_of_ne_zero hbne).trans hb)
  change (a / b).orderTop = _
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero hqne]
  apply congrArg (fun x : ℤ ↦ (x : WithTop ℤ))
  omega

/-- The order of `L(t)/G(t)` is the signed odd-series degree gap. -/
theorem orderTop_odd_quotient {G : (ZMod 2)[X]} {h : ℕ}
    (hh : 0 < h) (hdeg : G.natDegree = 2 * h) (hG : Squarefree G)
    {t : LaurentSeries (ZMod 2)} (ht : t.orderTop = ((-1 : ℤ) : WithTop ℤ)) :
    ((eulerDerivative G).eval₂ HahnSeries.C t / G.eval₂ HahnSeries.C t).orderTop =
      ((2 * (h : ℤ) - (eulerDerivative G).natDegree : ℤ) : WithTop ℤ) := by
  have hpositive : 0 < G.natDegree := by omega
  have hL := eulerDerivative_ne_zero hG hpositive
  rw [orderTop_eval₂_div_of_orderTop_eq_neg_one ht hL hG.ne_zero, hdeg]
  norm_cast

/-- The order of `Q(t)/((t+1)G(t))` is the signed even-series degree gap. -/
theorem orderTop_even_quotient {G : (ZMod 2)[X]} {h : ℕ}
    (hdeg : G.natDegree = 2 * h) (hG : G.eval 1 ≠ 0)
    {t : LaurentSeries (ZMod 2)} (ht : t.orderTop = ((-1 : ℤ) : WithTop ℤ)) :
    ((evenNumerator G).eval₂ HahnSeries.C t / ((t + 1) * G.eval₂ HahnSeries.C t)).orderTop =
      ((2 * (h : ℤ) + 1 - (evenNumerator G).natDegree : ℤ) : WithTop ℤ) := by
  have hGne : G ≠ 0 := fun hzero ↦ hG (by simp [hzero])
  have hlin : ((X : (ZMod 2)[X]) + 1).natDegree = 1 := by
    simpa only [map_one] using natDegree_X_add_C (1 : ZMod 2)
  have hlinne : (X : (ZMod 2)[X]) + 1 ≠ 0 := by
    intro hzero
    simp [hzero] at hlin
  have he := orderTop_eval₂_div_of_orderTop_eq_neg_one ht (evenNumerator_ne_zero hG)
    (mul_ne_zero hlinne hGne)
  rw [natDegree_mul hlinne hGne, hlin, hdeg] at he
  simp only [eval₂_mul, eval₂_add, eval₂_X, eval₂_one] at he
  rw [he]
  apply congrArg (fun n : ℤ ↦ (n : WithTop ℤ))
  push_cast
  ring

/-- Adding the undilated term `(t + 1)⁻¹` gives the numerator `Q(t)`. -/
theorem odd_quotient_add_inv_eq_even_quotient {G : (ZMod 2)[X]} (hG : G ≠ 0)
    {t : LaurentSeries (ZMod 2)} (ht : t.orderTop = ((-1 : ℤ) : WithTop ℤ)) :
    (eulerDerivative G).eval₂ HahnSeries.C t / G.eval₂ HahnSeries.C t + (t + 1)⁻¹ =
      (evenNumerator G).eval₂ HahnSeries.C t / ((t + 1) * G.eval₂ HahnSeries.C t) := by
  have hV := eval₂_ne_zero_of_orderTop_eq_neg_one ht hG
  have hlinear : (X : (ZMod 2)[X]) + 1 ≠ 0 :=
    by simpa only [map_one] using (X_add_C_ne_zero (1 : ZMod 2))
  have hT : t + 1 ≠ 0 := by
    simpa only [eval₂_add, eval₂_X, eval₂_one] using
      eval₂_ne_zero_of_orderTop_eq_neg_one ht hlinear
  rw [evenNumerator_eq]
  simp only [eval₂_add, eval₂_mul, eval₂_X, eval₂_one]
  field_simp

end NewmanParity
