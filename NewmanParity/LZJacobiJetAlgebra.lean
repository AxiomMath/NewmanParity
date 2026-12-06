module

public import NewmanParity.LZJacobiWindow
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Finite identities for theta-ratio expansions

The algebra here compares the fourth-order `q`-jets from the theta-ratio
formula with the Euler-product and Weierstrass expressions. Write
`s = ζ + ζ⁻¹` and `q = t²`.
-/

public section

namespace NewmanParity

section Algebra

variable {R : Type*} [CommRing R]

private theorem pow_eq_zero_of_le {x : R} {n k : ℕ} (hn : x ^ n = 0) (h : n ≤ k) :
    x ^ k = 0 := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add, hn, zero_mul]

/-- The fourth-order jet of the unweighted Euler product. -/
def jacobiEta4 (q : R) : R := 1 - q - q ^ 2

/-- The fourth-order jet of the normalized half characteristic, after
factoring out `1 + ζ⁻¹`. -/
def jacobiHalf4 (q s : R) : R := 1 + (s - 1) * q + (s ^ 2 - s - 1) * q ^ 3

/-- The eighth-order jet of an integral characteristic at `s = ζ + ζ⁻¹`. -/
@[expose] def jacobiIntegral8 (t s : R) : R := 1 + s * t + (s ^ 2 - 2) * t ^ 4

/-- The fourth-order jet of the unsquared Euler-product ratio. -/
def jacobiRatio4 (q s : R) : R :=
  1 + (2-s) * q + (6-3 * s) * q ^ 2 + (s ^ 2-8 * s + 12) * q ^ 3 + (3 * s ^ 2-19 * s + 26) * q ^ 4

/-- The fourth-order Weierstrass tail as a symmetric Laurent polynomial. -/
def jacobiTailSym4 (q s : R) : R :=
  (q + q ^ 2 + q ^ 3 + q ^ 4) * (s-2) + (2 * q ^ 2 + 2 * q ^ 4) * (s ^ 2-4) +
    3 * q ^ 3 * (s ^ 3-3 * s-2) + 4 * q ^ 4 * (s ^ 4-4 * s ^ 2)

/-- Factoring powers of `ζ` using `ζ ζ⁻¹ = 1` gives the symmetric tail. -/
theorem jacobiTailSym4_eq (q z zi : R) (hz : z * zi = 1) :
    jacobiWeierstrassTail4 q z zi = jacobiTailSym4 q (z + zi) := by
  unfold jacobiWeierstrassTail4 jacobiTailSym4
  linear_combination (-(2 * q ^ 2 + 2 * q ^ 4) * 2 - 9 * q ^ 3 * (z + zi) -
      4 * q ^ 4 * (4 * z ^ 2 + 4 * zi ^ 2 + 6 * z * zi-2)) * hz

/-- Factored finite half-characteristic at an elliptic argument. -/
theorem jacobiHalf4_factor (q z zi : R) (hz : z * zi = 1) :
    (1 + zi) + (z + zi ^ 2) * q + (z ^ 2 + zi ^ 3) * q ^ 3 = (1 + zi) * jacobiHalf4 q (z + zi) := by
  unfold jacobiHalf4
  linear_combination (-q - (1 + z + 2 * zi) * q ^ 3) * hz

/-- Finite equality of the product and the half-characteristic polynomials. -/
theorem jacobiHalf4_eta_mul {q : R} (hq : q ^ 5 = 0) (s : R) :
    jacobiHalf4 q (-s) = jacobiRatio4 q s * jacobiEta4 q ^ 3 := by
  unfold jacobiHalf4 jacobiRatio4 jacobiEta4
  ring_nf
  simp (disch := decide) only [pow_eq_zero_of_le hq, mul_zero, zero_mul, add_zero]
  ring

/-- The eta product through degree four. -/
theorem jacobiEta4_eq_prod {q : R} (hq : q ^ 5 = 0) :
    (∏ m ∈ Finset.range 4, (1 - q ^ (m + 1))) = jacobiEta4 q := by
  norm_num only [jacobiEta4, Finset.prod_range_succ, Finset.prod_range_zero, one_mul, pow_one]
  ring_nf
  simp (disch := decide) only [pow_eq_zero_of_le hq, zero_mul, add_zero]
  ring

private theorem jacobiRatio4_eta_sq {q : R} (hq : q ^ 5 = 0) (s : R) :
    jacobiRatio4 q s * jacobiEta4 q ^ 2 =
      ∏ m ∈ Finset.range 4, (1 - s * q ^ (m + 1) + q ^ (2 * (m + 1))) := by
  norm_num only [jacobiEta4, jacobiRatio4, Finset.prod_range_succ, Finset.prod_range_zero,
    one_mul, pow_one, Nat.reduceAdd, Nat.reduceMul]
  ring_nf
  simp (disch := decide) only [pow_eq_zero_of_le hq, mul_zero, zero_mul, add_zero]
  ring

/-- The Euler-product jet is the square of the unsquared Euler ratio. -/
theorem jacobiProduct4_eq_ratio_sq {q z zi : R} (hq : q ^ 5 = 0) (hz : z * zi = 1)
    (hu : IsUnit (jacobiEta4 q)) :
    jacobiProduct4 q z zi = jacobiRatio4 q (z + zi) ^ 2 := by
  apply (hu.pow 4).mul_right_cancel
  rw [← jacobiEta4_eq_prod hq, jacobiProduct4_mul_unweighted hq, jacobiEta4_eq_prod hq]
  rw [← mul_pow, show (4 : ℕ) = 2 * 2 by decide, pow_mul, ← mul_pow, jacobiRatio4_eta_sq hq]
  congr 1
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro m _
  let t := q ^ (m + 1)
  rw [show 2 * (m + 1) = (m + 1) * 2 by omega, pow_mul]
  change (1-z * t) * (1-zi * t) = 1-(z + zi) * t + t ^ 2
  linear_combination t ^ 2 * hz

private theorem integralPairDen {t : R} (ht : t ^ 9 = 0) :
    jacobiIntegral8 t 2 ^ 2 * jacobiIntegral8 t (-2) ^ 2 =
      let q := t ^ 2
      1 - 8 * q + 24 * q ^ 2 - 32 * q ^ 3 + 24 * q ^ 4 := by
  unfold jacobiIntegral8
  dsimp only
  ring_nf
  simp (disch := decide) only [pow_eq_zero_of_le ht, zero_mul, add_zero, sub_zero]

private theorem integralPairNum {t : R} (ht : t ^ 9 = 0) (s : R) :
    jacobiIntegral8 t s ^ 2 * jacobiIntegral8 t (-2) ^ 2 +
      jacobiIntegral8 t (-s) ^ 2 * jacobiIntegral8 t 2 ^ 2 =
      let q := t ^ 2
      2 + q * (2 * s ^ 2-16 * s + 8) + q ^ 2 * (12 * s ^ 2) +
        q ^ 3 * (-16 * s ^ 3 + 24 * s ^ 2-32) +
        q ^ 4 * (2 * s ^ 4 + 8 * s ^ 2-16) := by
  unfold jacobiIntegral8
  dsimp only
  ring_nf
  simp (disch := decide) only [pow_eq_zero_of_le ht, mul_zero, zero_mul, add_zero]
  ring

private theorem jacobiGeneratorBPolynomial {q : R} (hq : q ^ 5 = 0) (s : R) :
    jacobiRatio4 q s ^ 2 * (s + 10 + 12 * (s - 2) * jacobiTailSym4 q s) =
      s + 10 + q * (10 * s ^ 2-64 * s + 88) + q ^ 2 * (s ^ 3 + 108 * s ^ 2-516 * s + 592) +
        q ^ 3 * (-64 * s ^ 3 + 808 * s ^ 2-2560 * s + 2400) +
        q ^ 4 * (10 * s ^ 4-513 * s ^ 3 + 3976 * s ^ 2-10236 * s + 8512) := by
  unfold jacobiRatio4 jacobiTailSym4
  ring_nf
  simp (disch := decide) only [pow_eq_zero_of_le hq, mul_zero, zero_mul, add_zero]
  ring

/-- The finite identity for the sum of the three even-theta ratios, after
multiplying by the theta-null denominators. -/
theorem jacobiGeneratorB_den_mul {t : R} (ht : t ^ 9 = 0) (s : R) :
    let q := t ^ 2
    let i := jacobiIntegral8 t
    let h := jacobiHalf4 q
    (s + 2) * h s ^ 2 * (i 2 ^ 2 * i (-2) ^ 2) +
      4 * (i s ^ 2 * i (-2) ^ 2 + i (-s) ^ 2 * i 2 ^ 2) * h 2 ^ 2 =
      (jacobiRatio4 q s ^ 2 * (s + 10 + 12 * (s-2) * jacobiTailSym4 q s))*
        (h 2 ^ 2 * (i 2 ^ 2 * i (-2) ^ 2)) := by
  dsimp only
  rw [integralPairDen ht, integralPairNum ht, jacobiGeneratorBPolynomial
    (show (t ^ 2) ^ 5 = 0 by rw [← pow_mul]; exact pow_eq_zero_of_le ht (by decide))]
  generalize hq' : t ^ 2 = q
  have hq : q ^ 5 = 0 := by
    rw [← hq', ← pow_mul]
    exact pow_eq_zero_of_le ht (by decide)
  unfold jacobiHalf4
  ring_nf
  simp (disch := decide) only [pow_eq_zero_of_le hq, mul_zero, zero_mul, add_zero]
  ring

end Algebra

end NewmanParity
