module

public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring

/-!
# Coefficients of the half-integral-weight Hecke operators

These are the coefficient transformations in weights `3/2` and `1/2`, with the
normalization in which the latter has an integral formula. This module treats the
operators on coefficient functions and does not assert modularity of any trace series.
-/

public section

namespace NewmanParity

/-- The coefficient at a quotient index, taken as zero if the quotient is not integral. -/
@[expose] def coeffAtQuotient {R : Type*} [Zero R] (a : ℤ → R) (n d : ℤ) : R :=
  if d ∣ n then a (n / d) else 0

/-- The `T(p²)` coefficient formula in weight `3/2`. -/
def heckeThreeHalfCoeff (p : ℕ) [Fact p.Prime] (b : ℤ → ℤ) (n : ℤ) : ℤ :=
  b (n * (p : ℤ) ^ 2) + legendreSym p (-n) * b n +
    (p : ℤ) * coeffAtQuotient b n ((p : ℤ) ^ 2)

/-- The integral `T(p²)` coefficient formula in weight `1/2`. -/
def heckeOneHalfCoeff (p : ℕ) [Fact p.Prime] (a : ℤ → ℤ) (n : ℤ) : ℤ :=
  (p : ℤ) * a (n * (p : ℤ) ^ 2) + legendreSym p n * a n +
    coeffAtQuotient a n ((p : ℤ) ^ 2)

/-- The common characteristic-two coefficient action of the two Hecke operators. -/
@[expose] def heckeModTwoCoeff (p : ℕ) (a : ℤ → ZMod 2) (n : ℤ) : ZMod 2 :=
  a (n * (p : ℤ) ^ 2) + (if (p : ℤ) ∣ n then 0 else a n) +
    coeffAtQuotient a n ((p : ℤ) ^ 2)

/-- After reduction modulo two a quadratic character is the indicator of nondivisibility. -/
theorem cast_legendreSym_zmod_two (p : ℕ) [Fact p.Prime] (n : ℤ) :
    (legendreSym p n : ZMod 2) = if (p : ℤ) ∣ n then 0 else 1 := by
  by_cases hn : (p : ℤ) ∣ n
  · rw [ite_eq_left hn, (legendreSym.eq_zero_iff p n).mpr
      ((ZMod.intCast_zmod_eq_zero_iff_dvd n p).mpr hn), Int.cast_zero]
  · rw [ite_eq_right hn]
    have hz : (n : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd n p).mp hn
    rcases legendreSym.eq_one_or_neg_one p hz with h | h
    · simp [h]
    · rw [h, Int.cast_neg, Int.cast_one]
      decide

private theorem cast_coeffAtQuotient (a : ℤ → ℤ) (n d : ℤ) :
    ((coeffAtQuotient a n d : ℤ) : ZMod 2) = coeffAtQuotient (fun k ↦ (a k : ZMod 2)) n d := by
  by_cases h : d ∣ n <;> simp [coeffAtQuotient, h]

/-- Reduction of the weight-`3/2` formula at an odd prime. -/
theorem cast_heckeThreeHalfCoeff (p : ℕ) [Fact p.Prime] (hp : Odd p) (b : ℤ → ℤ) (n : ℤ) :
    (heckeThreeHalfCoeff p b n : ZMod 2) = heckeModTwoCoeff p (fun k ↦ (b k : ZMod 2)) n := by
  rw [heckeThreeHalfCoeff, heckeModTwoCoeff]
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, hp.natCast_zmod_two,
    cast_legendreSym_zmod_two, dvd_neg, cast_coeffAtQuotient, one_mul]
  split_ifs <;> simp

/-- Reduction of the weight-`1/2` formula at an odd prime. -/
theorem cast_heckeOneHalfCoeff (p : ℕ) [Fact p.Prime] (hp : Odd p) (a : ℤ → ℤ) (n : ℤ) :
    (heckeOneHalfCoeff p a n : ZMod 2) = heckeModTwoCoeff p (fun k ↦ (a k : ZMod 2)) n := by
  rw [heckeOneHalfCoeff, heckeModTwoCoeff]
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, hp.natCast_zmod_two,
    cast_legendreSym_zmod_two, cast_coeffAtQuotient, one_mul]
  split_ifs <;> simp

private def levelSixBadPrimeCount (u : ℕ) : ℕ :=
  (if 2 ∣ u then 1 else 0) + (if 3 ∣ u then 1 else 0)

/-- The signed weighted divisor expression used for level-six Hecke trace coefficients.
The count in the exponent is the number of primes of `6` that divide the divisor `u`. -/
def heckeTraceDivisorSum (m : ℕ) (B : ℕ → ℤ) : ℤ :=
  -∑ u ∈ m.divisors, ((2 : ℤ) ^ levelSixBadPrimeCount u * (u : ℤ)) * B (u ^ 2)

private theorem coprime_six_iff (u : ℕ) : u.Coprime 6 ↔ ¬2 ∣ u ∧ ¬3 ∣ u := by
  rw [show (6 : ℕ) = 2 * 3 by decide, Nat.coprime_mul_iff_right]
  exact and_congr (Nat.coprime_comm.trans Nat.prime_two.coprime_iff_not_dvd)
    (Nat.coprime_comm.trans Nat.prime_three.coprime_iff_not_dvd)

/-- In characteristic two the weighted divisor expression retains precisely the
indices coprime to six, with weight one. -/
theorem cast_heckeTraceDivisorSum (m : ℕ) (B : ℕ → ℤ) :
    (heckeTraceDivisorSum m B : ZMod 2) =
      ∑ u ∈ m.divisors.filter (fun u ↦ u.Coprime 6), (B (u ^ 2) : ZMod 2) := by
  rw [heckeTraceDivisorSum, Finset.sum_filter, Int.cast_neg, Int.cast_sum, ZMod.neg_eq_self_mod_two]
  apply Finset.sum_congr rfl
  intro u _
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat]
  have htwo : (2 : ZMod 2) = 0 := by decide
  simp only [htwo, coprime_six_iff, levelSixBadPrimeCount]
  by_cases h₂ : 2 ∣ u <;> by_cases h₃ : 3 ∣ u <;> simp [h₂, h₃]
  have ho : Odd u := Nat.coprime_two_left.mp (Nat.prime_two.coprime_iff_not_dvd.mpr h₂)
  simp [ho.natCast_zmod_two]


/-- The coefficient function of the monomial `q^k`. -/
def exponentSpike (k n : ℤ) : ℤ := if n = k then 1 else 0

private theorem coeffAtQuotient_exponentSpike (k n r : ℤ) (hr : r ≠ 0) :
    coeffAtQuotient (exponentSpike k) n r = exponentSpike (k * r) n := by
  by_cases h : r ∣ n
  · have he : n / r = k ↔ n = k * r := by
      constructor
      · intro e
        rw [← e, Int.ediv_mul_cancel h]
      · intro e
        apply mul_right_cancel₀ hr
        rwa [Int.ediv_mul_cancel h]
    simp only [coeffAtQuotient, ite_eq_left h, exponentSpike, he]
  · have he : n ≠ k * r := fun e ↦ h ⟨k, e.trans (mul_comm _ _)⟩
    simp only [coeffAtQuotient, ite_eq_right h, exponentSpike, ite_eq_right he]

private theorem exponentSpike_mul_index (k n r : ℤ) (hr : r ≠ 0) :
    exponentSpike k (n * r) = if r ∣ k then exponentSpike (k / r) n else 0 := by
  by_cases h : r ∣ k
  · have he : n * r = k ↔ n = k / r := by
      constructor
      · intro e
        apply mul_right_cancel₀ hr
        rwa [Int.ediv_mul_cancel h]
      · intro e
        rw [e, Int.ediv_mul_cancel h]
    simp only [ite_eq_left h, exponentSpike, he]
  · have he : n * r ≠ k := fun e ↦ h ⟨n, e.symm.trans (mul_comm _ _)⟩
    simp only [ite_eq_right h, exponentSpike, ite_eq_right he]

private theorem mul_exponentSpike (f : ℤ → ℤ) (k n : ℤ) :
    f n * exponentSpike k n = f k * exponentSpike k n := by
  by_cases h : n = k
  · rw [h]
  · simp only [exponentSpike, ite_eq_right h, mul_zero]

private theorem coeffAtQuotient_eq_of_eq_at_neg {a b : ℤ → ℤ}
    (hab : ∀ n < 0, a n = b n) {n r : ℤ} (hn : n < 0) (hr : 0 < r) :
    coeffAtQuotient a n r = coeffAtQuotient b n r := by
  by_cases h : r ∣ n
  · have hneg : n / r < 0 := by
      by_contra! hq
      exact hn.not_ge (Int.ediv_mul_cancel h ▸ mul_nonneg hq hr.le)
    simp only [coeffAtQuotient, ite_eq_left h, hab _ hneg]
  · simp only [coeffAtQuotient, ite_eq_right h]

private theorem prime_sq_int_pos (p : ℕ) [hp : Fact p.Prime] : 0 < (p : ℤ) ^ 2 :=
  pow_pos (by exact_mod_cast hp.out.pos) _

/-- The negative coefficients of `T(p²)` in weight `3/2` only depend on the negative
coefficients of the input. A single pole at exponent `-D` produces the three indicated
principal-part terms, omitting the quotient term if `p²` does not divide `D`. -/
theorem heckeThreeHalfCoeff_principal (p : ℕ) [Fact p.Prime] {b : ℤ → ℤ} (D : ℤ)
    (hb : ∀ n < 0, b n = exponentSpike (-D) n) {n : ℤ} (hn : n < 0) :
    heckeThreeHalfCoeff p b n =
      (p : ℤ) * exponentSpike (-(D * (p : ℤ) ^ 2)) n + legendreSym p D * exponentSpike (-D) n +
      (if (p : ℤ) ^ 2 ∣ D then exponentSpike (-(D / (p : ℤ) ^ 2)) n else 0) := by
  have hr := prime_sq_int_pos p
  rw [heckeThreeHalfCoeff, hb _ (mul_neg_of_neg_of_pos hn hr), hb _ hn,
    coeffAtQuotient_eq_of_eq_at_neg hb hn hr, coeffAtQuotient_exponentSpike _ _ _ hr.ne',
    exponentSpike_mul_index _ _ _ hr.ne', mul_exponentSpike (fun k ↦ legendreSym p (-k))]
  simp only [dvd_neg, neg_neg, neg_mul]
  by_cases h : (p : ℤ) ^ 2 ∣ D
  · simp only [ite_eq_left h, Int.neg_ediv_of_dvd h]
    ac_rfl
  · simp only [ite_eq_right h]
    ac_rfl

/-- The corresponding principal-part calculation in weight `1/2`. The factors
`p` in the two noncentral terms are transposed compared with weight `3/2`. -/
theorem heckeOneHalfCoeff_principal (p : ℕ) [Fact p.Prime] {a : ℤ → ℤ} (d : ℤ)
    (ha : ∀ n < 0, a n = exponentSpike (-d) n) {n : ℤ} (hn : n < 0) :
    heckeOneHalfCoeff p a n =
      exponentSpike (-(d * (p : ℤ) ^ 2)) n + legendreSym p (-d) * exponentSpike (-d) n +
      (if (p : ℤ) ^ 2 ∣ d then (p : ℤ) * exponentSpike (-(d / (p : ℤ) ^ 2)) n else 0) := by
  have hr := prime_sq_int_pos p
  rw [heckeOneHalfCoeff, ha _ (mul_neg_of_neg_of_pos hn hr), ha _ hn,
    coeffAtQuotient_eq_of_eq_at_neg ha hn hr, coeffAtQuotient_exponentSpike _ _ _ hr.ne',
    exponentSpike_mul_index _ _ _ hr.ne', mul_exponentSpike (legendreSym p)]
  simp only [dvd_neg, neg_mul]
  by_cases h : (p : ℤ) ^ 2 ∣ d
  · simp only [ite_eq_left h, Int.neg_ediv_of_dvd h]
    ac_rfl
  · simp only [ite_eq_right h, mul_zero]
    ac_rfl

end NewmanParity
