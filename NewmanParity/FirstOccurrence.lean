module

public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Perfect

/-!
# Polynomial degrees for the first-occurrence calculation

For a reciprocal square-free polynomial `G` over `ZMod 2` of degree `2h`, the
Euler derivative `X * G.derivative` has degree between `h` and `2h - 1`.
The numerator of the sum with `1 / (X + 1)` is nonzero when `G.eval 1 = 1`.
-/

public section

namespace NewmanParity

open Polynomial

/-- The polynomial `L = XG′` in the odd series. -/
noncomputable def eulerDerivative (G : (ZMod 2)[X]) : (ZMod 2)[X] := X * G.derivative

theorem eulerDerivative_eq (G : (ZMod 2)[X]) : eulerDerivative G = X * G.derivative := by
  rw [eulerDerivative]

/-- The numerator of `L/G + 1/(X+1)`, over the denominator `(X+1)G`. -/
noncomputable def evenNumerator (G : (ZMod 2)[X]) : (ZMod 2)[X] := (X + 1) * eulerDerivative G + G

theorem evenNumerator_eq (G : (ZMod 2)[X]) :
    evenNumerator G = (X + 1) * eulerDerivative G + G := by
  rw [evenNumerator]

/-- The Euler derivative retains exactly the odd-degree terms. -/
theorem coeff_eulerDerivative (G : (ZMod 2)[X]) (i : ℕ) :
    (eulerDerivative G).coeff i = G.coeff i * (i : ZMod 2) := by
  cases i with
  | zero => simp [eulerDerivative, mul_coeff_zero]
  | succ i => simp [eulerDerivative, coeff_X_mul, coeff_derivative, Nat.cast_succ]

/-- The Euler derivative of a square-free polynomial of positive degree is nonzero. -/
theorem eulerDerivative_ne_zero {G : (ZMod 2)[X]} (hG : Squarefree G)
    (hdeg : 0 < G.natDegree) : eulerDerivative G ≠ 0 := by
  have hsep : G.Separable := PerfectField.separable_iff_squarefree.mpr hG
  have hder : G.derivative ≠ 0 := by
    intro hzero
    rw [separable_def, hzero, isCoprime_zero_right] at hsep
    exact hdeg.ne' (natDegree_eq_zero_of_isUnit hsep)
  exact mul_ne_zero X_ne_zero hder

/-- Reflection of the coefficients of an even-degree reciprocal polynomial also
reflects the coefficients of its Euler derivative, with the same reflection width. -/
theorem coeff_eulerDerivative_reflect {G : (ZMod 2)[X]} {h i : ℕ}
    (hdeg : G.natDegree = 2 * h) (hrev : G.reverse = G) (hi : i ≤ 2 * h) :
    (eulerDerivative G).coeff (2 * h - i) = (eulerDerivative G).coeff i := by
  have hcoeff := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff i) hrev
  change G.reverse.coeff i = G.coeff i at hcoeff
  rw [coeff_reverse, hdeg, revAt_le hi] at hcoeff
  have hcast : ((2 * h - i : ℕ) : ZMod 2) = (i : ZMod 2) :=
    (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (by omega)
  simp only [coeff_eulerDerivative, hcoeff, hcast]

/-- Applying the Euler derivative does not increase the degree. -/
theorem natDegree_eulerDerivative_le (G : (ZMod 2)[X]) :
    (eulerDerivative G).natDegree ≤ G.natDegree := by
  by_cases hdeg : G.natDegree = 0
  · simp [eulerDerivative, derivative_of_natDegree_zero hdeg]
  · calc
      (eulerDerivative G).natDegree ≤ (X : (ZMod 2)[X]).natDegree + G.derivative.natDegree :=
        natDegree_mul_le
      _ ≤ G.natDegree := by
        rw [natDegree_X]
        have := natDegree_derivative_le G
        omega

/-- At positive even degree, the top term of `G` vanishes in `XG′`. -/
theorem natDegree_eulerDerivative_lt {G : (ZMod 2)[X]} {h : ℕ}
    (hh : 0 < h) (hdeg : G.natDegree = 2 * h) :
    (eulerDerivative G).natDegree < 2 * h := by
  have hle := (natDegree_eulerDerivative_le G).trans hdeg.le
  by_contra! hn
  have heq : (eulerDerivative G).natDegree = 2 * h := le_antisymm hle hn
  have hcoeff : (eulerDerivative G).coeff (2 * h) = 0 := by
    rw [coeff_eulerDerivative, Nat.cast_mul]
    have htwo : (2 : ZMod 2) = 0 := by decide
    simp [htwo]
  have hzero : eulerDerivative G = 0 := by
    apply leadingCoeff_eq_zero.mp
    simpa [leadingCoeff, heq] using hcoeff
  simp [hzero] at heq
  omega

/-- Reflection puts at least one nonzero term of the Euler derivative at or above `h`. -/
theorem le_natDegree_eulerDerivative {G : (ZMod 2)[X]} {h : ℕ}
    (hh : 0 < h) (hdeg : G.natDegree = 2 * h) (hrev : G.reverse = G)
    (hG : Squarefree G) : h ≤ (eulerDerivative G).natDegree := by
  let k := (eulerDerivative G).natDegree
  have hk : k ≤ 2 * h := (natDegree_eulerDerivative_lt hh hdeg).le
  have hne : (eulerDerivative G).coeff k ≠ 0 :=
    leadingCoeff_ne_zero.mpr (eulerDerivative_ne_zero hG (by omega))
  have hreflect : (eulerDerivative G).coeff (2 * h - k) ≠ 0 :=
    (coeff_eulerDerivative_reflect hdeg hrev hk).trans_ne hne
  have hle := le_natDegree_of_ne_zero hreflect
  change 2 * h - k ≤ k at hle
  omega

/-- The odd-series degree gap is positive and at most half the degree of `G`. -/
theorem odd_degreeGap_bounds {G : (ZMod 2)[X]} {h : ℕ}
    (hh : 0 < h) (hdeg : G.natDegree = 2 * h) (hrev : G.reverse = G)
    (hG : Squarefree G) :
    0 < 2 * h - (eulerDerivative G).natDegree ∧
      2 * h - (eulerDerivative G).natDegree ≤ h := by
  have := natDegree_eulerDerivative_lt hh hdeg
  have := le_natDegree_eulerDerivative hh hdeg hrev hG
  omega

@[simp]
theorem eval_one_evenNumerator (G : (ZMod 2)[X]) : (evenNumerator G).eval 1 = G.eval 1 := by
  simp only [evenNumerator, eval_add, eval_mul, eval_X, eval_one]
  have htwo : (1 + 1 : ZMod 2) = 0 := by decide
  rw [htwo, zero_mul, zero_add]

/-- Evaluation at `1` witnesses that the even numerator is nonzero. -/
theorem evenNumerator_ne_zero {G : (ZMod 2)[X]} (hG : G.eval 1 ≠ 0) :
    evenNumerator G ≠ 0 := by
  intro heq
  have h := eval_one_evenNumerator G
  rw [heq, eval_zero] at h
  exact hG h.symm

/-- The even numerator has degree no greater than that of `G`. -/
theorem natDegree_evenNumerator_le {G : (ZMod 2)[X]} {h : ℕ}
    (hh : 0 < h) (hdeg : G.natDegree = 2 * h) :
    (evenNumerator G).natDegree ≤ 2 * h := by
  apply natDegree_add_le_of_degree_le _ hdeg.le
  have hlin : ((X : (ZMod 2)[X]) + 1).natDegree = 1 := by
    simpa only [map_one] using natDegree_X_add_C (1 : ZMod 2)
  have hbound := natDegree_mul_le_of_le hlin.le (Nat.le_sub_one_of_lt
    (natDegree_eulerDerivative_lt hh hdeg))
  exact hbound.trans (by omega)

/-- For an integer larger than `2h + 1`, the even-series degree gap is strictly
smaller than that integer. -/
theorem even_degreeGap_lt {G : (ZMod 2)[X]} {h ℓ : ℕ}
    (hh : 0 < h) (hdeg : G.natDegree = 2 * h) (hℓ : 2 * h + 1 < ℓ) :
    0 < 2 * h + 1 - (evenNumerator G).natDegree ∧
      2 * h + 1 - (evenNumerator G).natDegree < ℓ := by
  have := natDegree_evenNumerator_le hh hdeg
  omega

end NewmanParity
