module

public import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Denominator and binary reduction of Zagier's index-six Jacobi expression

Write `a = φ̃₋₂,₁`, `b = φ̃₀,₁`, `E = E₄`, and `F = E₆`. The displayed
expression in [Zagier, §8, p. 18 of the linked preprint] is
`zagierJacobiSixNumerator a b E F / 12^5`. The following identity clears the
powers of two in this denominator after writing `b = a + 12 v`,
`E₄ = 1 + 240 e` and `E₆ = 1 − 504 f`. It is an algebraic identity, not
an assertion of modularity or equality to a trace.
-/

public section

namespace NewmanParity

/-- The numerator in Zagier's displayed formula for `φ^(6)`. -/
@[expose] def zagierJacobiSixNumerator {R : Type*} [CommRing R] (a b e4 e6 : R) : R :=
  a * (e4 * b ^ 5 - 5 * e6 * a * b ^ 4 + 10 * e4 ^ 2 * a ^ 2 * b ^ 3 -
    10 * e4 * e6 * a ^ 3 * b ^ 2 + (8 * e6 ^ 2 - 3 * e4 ^ 3) * a ^ 4 * b -
    e4 ^ 2 * e6 * a ^ 5)

/-- Ring homomorphisms commute with the displayed Jacobi numerator. -/
theorem map_zagierJacobiSixNumerator {R S : Type*} [CommRing R] [CommRing S]
    (g : R →+* S) (a b e4 e6 : R) :
    g (zagierJacobiSixNumerator a b e4 e6) =
      zagierJacobiSixNumerator (g a) (g b) (g e4) (g e6) := by
  simp only [zagierJacobiSixNumerator, map_add, map_sub, map_mul, map_pow, map_ofNat]

/-- An integral polynomial for `3 φ^(6)` when `12 h = 5 e + 7 f`. In the
Jacobi application this last relation is a divisor-sum identity. -/
@[expose] def zagierJacobiSixIntegral {R : Type*} [CommRing R] (a v e f h : R) : R :=
  a ^ 6 * (-500 * e ^ 3 + 350 * e ^ 2 * f + 42 * f * h) +
    a ^ 5 * v * (-6000 * e ^ 3 + 175 * e ^ 2 + 350 * e * f + 3 * h + 294 * f ^ 2) +
    a ^ 4 * v ^ 2 * (3000 * e ^ 2 + 2100 * e * f + 60 * h) +
    a ^ 3 * v ^ 3 * (12000 * e ^ 2 + 150 * e + 210 * f) +
    a ^ 2 * v ^ 4 * (300 * e + 630 * f) + a * v ^ 5 * (720 * e + 3)

/-- Ring homomorphisms commute with the integral polynomial. -/
theorem map_zagierJacobiSixIntegral {R S : Type*} [CommRing R] [CommRing S]
    (g : R →+* S) (a v e f h : R) :
    g (zagierJacobiSixIntegral a v e f h) =
      zagierJacobiSixIntegral (g a) (g v) (g e) (g f) (g h) := by
  simp only [zagierJacobiSixIntegral, map_add, map_mul, map_pow, map_neg, map_ofNat]

/-- Exact denominator identity for the index-six formula. -/
theorem three_mul_zagierJacobiSixNumerator {R : Type*} [CommRing R]
    (a v e f h : R) (hh : 12 * h = 5 * e + 7 * f) :
    3 * zagierJacobiSixNumerator a (a + 12 * v) (1 + 240 * e) (1 - 504 * f) =
      12 ^ 5 * zagierJacobiSixIntegral a v e f h := by
  unfold zagierJacobiSixNumerator zagierJacobiSixIntegral
  linear_combination -62208 * a ^ 4 * (14 * a ^ 2 * f + a * v + 20 * v ^ 2) * hh

/-- Reduction of the integral index-six expression in any ring of
characteristic two. The odd clearing factor `3` has disappeared. -/
theorem zagierJacobiSixIntegral_charTwo {R : Type*} [CommRing R] [CharP R 2]
    (a v e f h : R) :
    zagierJacobiSixIntegral a v e f h = a * v ^ 5 + a ^ 5 * v * (e ^ 2 + h) := by
  have ht : (2 : R) = 0 := CharP.cast_eq_zero R 2
  unfold zagierJacobiSixIntegral
  linear_combination
    (a ^ 6 * (-250 * e ^ 3 + 175 * e ^ 2 * f + 21 * f * h) +
      a ^ 5 * v * (-3000 * e ^ 3 + 87 * e ^ 2 + 175 * e * f + h + 147 * f ^ 2) +
      a ^ 4 * v ^ 2 * (1500 * e ^ 2 + 1050 * e * f + 30 * h) +
      a ^ 3 * v ^ 3 * (6000 * e ^ 2 + 75 * e + 105 * f) +
      a ^ 2 * v ^ 4 * (150 * e + 315 * f) + a * v ^ 5 * (360 * e + 1)) * ht

end NewmanParity
