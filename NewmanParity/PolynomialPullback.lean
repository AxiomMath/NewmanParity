module

public import NewmanParity.FirstOccurrence
public import NewmanParity.PolynomialConstruction
public import Mathlib.FieldTheory.Separable
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Simplicity of the roots of the cleared polynomial

The Euler derivative of the cleared transform is computed before evaluating.
In characteristic two the derivative of every power `(X + 1)^(4i)` vanishes.
The remaining term at a root is nonzero because the input polynomial is separable
and its constant coefficient is nonzero.
-/

public section

namespace NewmanParity

open Polynomial
open scoped BigOperators

private theorem derivative_euler_clearing_term (a : ZMod 2) (m i : ℕ) :
    eulerDerivative (C a * X ^ m * (X + 1) ^ (4 * i)) =
      C (a * (m : ZMod 2)) * X ^ m * (X + 1) ^ (4 * i) := by
  rw [eulerDerivative_eq, derivative_mul, derivative_pow]
  have h4 : ((4 : ℕ) : ZMod 2) = 0 := by decide
  rw [Nat.cast_mul, h4, zero_mul, map_zero, zero_mul, zero_mul, mul_zero, add_zero]
  rw [derivative_mul, derivative_C, zero_mul, zero_add, derivative_X_pow, map_mul]
  cases m with
  | zero => simp
  | succ m =>
    simp only [Nat.add_one_sub_one, pow_succ']
    ring

private theorem euler_clearedJPolynomial_sum (P : (ZMod 2)[X]) :
    eulerDerivative (clearedJPolynomial P) =
      ∑ i ∈ Finset.range (P.natDegree + 1),
        C (P.coeff i * ((P.natDegree - i : ℕ) : ZMod 2)) *
          X ^ (P.natDegree - i) * (X + 1) ^ (4 * i) := by
  rw [eulerDerivative_eq, clearedJPolynomial_eq_sum, map_sum, Finset.mul_sum]
  simp only [← eulerDerivative_eq, derivative_euler_clearing_term]

private theorem eval₂_euler_clearedJPolynomial {K : Type*} [Field K] (f : ZMod 2 →+* K)
    {x : K} (hx : x ≠ 0) (P : (ZMod 2)[X]) :
    (eulerDerivative (clearedJPolynomial P)).eval₂ f x =
      (P.natDegree : K) * (clearedJPolynomial P).eval₂ f x +
        x ^ P.natDegree * (eulerDerivative P).eval₂ f ((x + 1) ^ 4 / x) := by
  have hBd : (eulerDerivative P).natDegree < P.natDegree + 1 := by
    exact Nat.lt_succ_of_le (natDegree_eulerDerivative_le P)
  rw [euler_clearedJPolynomial_sum, eval₂_finsetSum, clearedJPolynomial_eq_sum, eval₂_finsetSum,
    eval₂_eq_sum_range' f hBd, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ P.natDegree := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hcast : (((P.natDegree - i : ℕ)) : ZMod 2) = (P.natDegree : ZMod 2) + (i : ZMod 2) := by
    rw [← Nat.cast_add, ZMod.natCast_eq_natCast_iff']
    omega
  simp only [eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, eval₂_add, eval₂_one, coeff_eulerDerivative,
    map_mul, hcast, map_add, map_natCast, eval₂_natCast, div_pow, ← pow_mul]
  conv_rhs =>
    congr
    · skip
    · congr
      · rw [← Nat.sub_add_cancel hi', pow_add]
      · skip
  field_simp

/-- A monic, separable input whose constant coefficient is nonzero has a
separable cleared transform. The nonzero constant coefficient excludes the
ramified value `0` of the substitution. -/
theorem separable_clearedJPolynomial {P : (ZMod 2)[X]} (hP : P.Monic)
    (hsep : P.Separable) (hconstant : P.eval 0 ≠ 0) : (clearedJPolynomial P).Separable := by
  apply EuclideanDomain.isCoprime_of_dvd (fun h ↦ (monic_clearedJPolynomial hP).ne_zero h.1)
  intro A hA _ hVdvd hDdvd
  let K := AlgebraicClosure (ZMod 2)
  let f : ZMod 2 →+* K := algebraMap (ZMod 2) K
  have hdegree : (A.map f).degree ≠ 0 := by
    rw [degree_map_eq_of_injective f.injective]
    exact fun h ↦ hA (isUnit_iff_degree_eq_zero.mpr h)
  obtain ⟨x, hxA⟩ := IsAlgClosed.exists_root (A.map f) hdegree
  rw [IsRoot, eval_map] at hxA
  have hV := eval₂_eq_zero_of_dvd_of_eval₂_eq_zero f x hVdvd hxA
  have hD := eval₂_eq_zero_of_dvd_of_eval₂_eq_zero f x hDdvd hxA
  have hx : x ≠ 0 := by
    rintro rfl
    rw [← map_zero f, eval₂_at_apply, eval_zero_clearedJPolynomial hP, map_one] at hV
    exact one_ne_zero (hV.trans (map_zero f))
  let y := (x + 1) ^ 4 / x
  have hyroot : P.eval₂ f y = 0 := by
    rw [eval₂_clearedJPolynomial f hx] at hV
    exact (mul_eq_zero.mp hV).resolve_left (pow_ne_zero _ hx)
  have hy : y ≠ 0 := by
    intro hy0
    rw [hy0, ← map_zero f, eval₂_at_apply] at hyroot
    exact hconstant (f.injective hyroot)
  have hyder := hsep.eval₂_derivative_ne_zero f hyroot
  have hE := eval₂_euler_clearedJPolynomial f hx P
  rw [eulerDerivative_eq, eval₂_mul, hD, mul_zero, hV, mul_zero, zero_add,
    eulerDerivative_eq, eval₂_mul, eval₂_X] at hE
  exact (mul_ne_zero (pow_ne_zero _ hx) (mul_ne_zero hy hyder)) hE.symm

/-- Consequently the reciprocal gcd is square-free. -/
theorem squarefree_edgePolynomial {P : (ZMod 2)[X]} (hP : P.Monic)
    (hsep : P.Separable) (hconstant : P.eval 0 ≠ 0) : Squarefree (edgePolynomial P) :=
  ((separable_clearedJPolynomial hP hsep hconstant).of_dvd
    (edgePolynomial_dvd_clearedJPolynomial P)).squarefree

end NewmanParity
