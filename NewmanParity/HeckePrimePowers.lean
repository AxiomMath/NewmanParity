module

public import NewmanParity.HalfIntegralHecke
import Mathlib.Tactic.Ring

/-!
# Prime-power Hecke recurrences in characteristic two

On the exponents `d * p^(2j)`, when `p²` does not divide `d`, the prime Hecke
operator shifts the index one step in either direction. At the first index there
is a diagonal contribution if `p` does not divide `d`. The recurrence for the
operators `β(p^k)` gives a finite weighted sum along this chain.
-/

public section

open Finset

namespace NewmanParity

/-- Lee and Zamorzaev's characteristic-two prime-power recursion, with initial
terms the identity and the coefficient action of `T(p²)`. -/
@[expose] def heckeBetaPrime (p : ℕ) : ℕ → (ℤ → ZMod 2) → (ℤ → ZMod 2)
  | 0, b => b
  | 1, b => heckeModTwoCoeff p b
  | k + 2, b => heckeBetaPrime p (k + 1) (heckeModTwoCoeff p b) + heckeBetaPrime p k b

private def chainStep (e : ZMod 2) (b : ℕ → ZMod 2) : ℕ → ZMod 2
  | 0 => b 1 + e * b 0
  | j + 1 => b (j + 2) + b j

private def chainSum (e : ZMod 2) : ℕ → (ℕ → ZMod 2) → ZMod 2
  | 0, b => b 0
  | k + 1, b => e * chainSum e k b + b (k + 1)

private theorem chainSum_eq_sum (e : ZMod 2) (k : ℕ) (b : ℕ → ZMod 2) :
    chainSum e k b = ∑ j ∈ range (k + 1), e ^ (k - j) * b j := by
  induction k with
  | zero => simp [chainSum]
  | succ k ih =>
      rw [chainSum, ih, sum_range_succ (n := k + 1), mul_sum]
      simp only [Nat.sub_self, pow_zero, one_mul]
      congr 1
      refine sum_congr rfl fun j hj ↦ ?_
      have h : k + 1 - j = (k - j) + 1 := by have := mem_range.mp hj; omega
      rw [h, pow_succ]
      ac_rfl

private theorem chainSum_step (e : ZMod 2) (k : ℕ) (b : ℕ → ZMod 2) :
    chainSum e (k + 1) (chainStep e b) = chainSum e (k + 2) b + chainSum e k b := by
  induction k with
  | zero => simp [chainSum, chainStep]; ring
  | succ k ih =>
      change e * chainSum e (k + 1) (chainStep e b) + (b (k + 3) + b (k + 1)) =
        (e * chainSum e (k + 2) b + b (k + 3)) + (e * chainSum e k b + b (k + 1))
      rw [ih]
      ring

private def chainSample (p : ℕ) (d : ℤ) (b : ℤ → ZMod 2) (j : ℕ) : ZMod 2 :=
  b (d * (p : ℤ) ^ (2 * j))

private def chainBoundary (p : ℕ) (d : ℤ) : ZMod 2 :=
  if (p : ℤ) ∣ d then 0 else 1

private theorem chainSample_step {p : ℕ} (hp : p ≠ 0) {d : ℤ} (hd : ¬(p : ℤ) ^ 2 ∣ d)
    (b : ℤ → ZMod 2) :
    chainSample p d (heckeModTwoCoeff p b) = chainStep (chainBoundary p d) (chainSample p d b) := by
  funext j
  cases j with
  | zero =>
      simp only [chainSample, Nat.mul_zero, pow_zero, mul_one, heckeModTwoCoeff, coeffAtQuotient,
        ite_eq_right hd, add_zero, chainStep, chainBoundary]
      split_ifs <;> simp
  | succ j =>
      let r := (p : ℤ)
      have hr : r ^ 2 ≠ 0 := pow_ne_zero _ (by dsimp only [r]; exact_mod_cast hp)
      have he (k : ℕ) : d * r ^ (2 * (k + 1)) = (d * r ^ (2 * k)) * r ^ 2 := by
        rw [Nat.mul_succ, pow_add, mul_assoc]
      have hdiv : r ^ 2 ∣ d * r ^ (2 * (j + 1)) :=
        ⟨d * r ^ (2 * j), by rw [he, mul_comm]⟩
      have hdiv' : r ∣ d * r ^ (2 * (j + 1)) :=
        (show r ∣ r ^ 2 by rw [pow_two]; exact dvd_mul_right _ _).trans hdiv
      have hquot : (d * r ^ (2 * (j + 1))) / r ^ 2 = d * r ^ (2 * j) := by
        rw [he, Int.mul_ediv_cancel _ hr]
      change heckeModTwoCoeff p b (d * r ^ (2 * (j + 1))) =
        b (d * r ^ (2 * (j + 2))) + b (d * r ^ (2 * j))
      unfold heckeModTwoCoeff coeffAtQuotient
      change b (d * r ^ (2 * (j + 1)) * r ^ 2) +
        (if r ∣ d * r ^ (2 * (j + 1)) then 0 else b (d * r ^ (2 * (j + 1)))) +
        (if r ^ 2 ∣ d * r ^ (2 * (j + 1)) then b ((d * r ^ (2 * (j + 1))) / r ^ 2) else 0) = _
      rw [ite_eq_left hdiv', ite_eq_left hdiv, hquot, add_zero, ← he (j + 1)]

private theorem heckeBetaPrime_eq_chainSum {p : ℕ} (hp : p ≠ 0) {d : ℤ}
    (hd : ¬(p : ℤ) ^ 2 ∣ d) (k : ℕ) (b : ℤ → ZMod 2) :
    heckeBetaPrime p k b d = chainSum (chainBoundary p d) k (chainSample p d b) := by
  induction k using Nat.strong_induction_on generalizing b with
  | ind k ih =>
      rcases k with _ | _ | k
      · simp [heckeBetaPrime, chainSum, chainSample]
      · have h := congrFun (chainSample_step hp hd b) 0
        simpa [heckeBetaPrime, chainSample, chainSum, chainStep, add_comm] using h
      · change heckeBetaPrime p (k + 1) (heckeModTwoCoeff p b) d + heckeBetaPrime p k b d = _
        rw [ih (k + 1) (by omega), ih k (by omega), chainSample_step hp hd, chainSum_step]
        have h : (2 : ZMod 2) = 0 := by decide
        ring_nf
        simp [h]

/-- At an index not divisible by `p²`, applying `β(p^k)` is a sum over the
indices `d * p^(2j)`. The weight vanishes for `j < k` if `p` divides `d`. -/
theorem heckeBetaPrime_apply {p : ℕ} (hp : p ≠ 0) {d : ℤ} (hd : ¬(p : ℤ) ^ 2 ∣ d)
    (k : ℕ) (b : ℤ → ZMod 2) :
    heckeBetaPrime p k b d = ∑ j ∈ range (k + 1),
      (if (p : ℤ) ∣ d then (0 : ZMod 2) else 1) ^ (k - j) * b (d * (p : ℤ) ^ (2 * j)) := by
  rw [heckeBetaPrime_eq_chainSum hp hd, chainSum_eq_sum]
  rfl


private theorem coprime_pow_left_iff_nonzero {p d e : ℕ} (he : e ≠ 0) :
    (p ^ e).Coprime d ↔ p.Coprime d :=
  ⟨fun h ↦ h.coprime_dvd_left (dvd_pow_self p he), fun h ↦ h.pow_left e⟩

/-- The prime-power coefficient formula written as a sum over the divisors of `p^k`.
At a square-free index the selector says that the complementary divisor is coprime
 to that index. -/
theorem heckeBetaPrime_apply_divisors {p : ℕ} (hp : p.Prime) {d : ℕ} (hd : ¬p ^ 2 ∣ d)
    (k : ℕ) (b : ℤ → ZMod 2) :
    heckeBetaPrime p k b d = ∑ u ∈ (p ^ k).divisors,
      if (p ^ k / u).Coprime d then b ((d : ℤ) * (u : ℤ) ^ 2) else 0 := by
  have hd' : ¬(p : ℤ) ^ 2 ∣ (d : ℤ) := by exact_mod_cast hd
  rw [heckeBetaPrime_apply hp.ne_zero hd', Nat.sum_divisors_prime_pow hp]
  apply sum_congr rfl
  intro j hj
  have hj' : j ≤ k := Nat.le_of_lt_succ (mem_range.mp hj)
  have hmul : p ^ k = p ^ (k - j) * p ^ j := by rw [← pow_add, Nat.sub_add_cancel hj']
  have hdiv : p ^ k / p ^ j = p ^ (k - j) := by
    conv_lhs => rw [hmul]
    exact Nat.mul_div_cancel _ (pow_pos hp.pos _)
  have hcast : ((p : ℤ) ∣ (d : ℤ)) ↔ p ∣ d := by exact_mod_cast Iff.rfl
  rw [hdiv, Nat.cast_pow, ← pow_mul, Nat.mul_comm j 2]
  simp only [hcast]
  by_cases he : k - j = 0
  · simp [he]
  · simp only [coprime_pow_left_iff_nonzero he, hp.coprime_iff_not_dvd]
    by_cases h : p ∣ d <;> simp [he, h]

end NewmanParity
