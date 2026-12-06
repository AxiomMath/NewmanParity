module

public import NewmanParity.HeckeDuality
import Mathlib.Data.Nat.Factorization.Induction

/-!
# Removing the bad primes from the Hecke divisor sums

The two bad primes of level six can be removed from the operator index. The
complementary-divisor selector is unchanged at discriminants prime to six.
-/

public section

open Finset

namespace NewmanParity

private theorem exists_coprime_six_split (m : ℕ) (hm : m ≠ 0) :
    ∃ M N k : ℕ, m = M * N ∧ M.Coprime 6 ∧ N ∣ 6 ^ k := by
  induction m using Nat.recOnPrimePow with
  | zero => exact (hm rfl).elim
  | one => exact ⟨1, 1, 0, by simp⟩
  | prime_pow_mul a p j hp ha hj ih =>
      have hane : a ≠ 0 := fun h ↦ ha (h ▸ dvd_zero p)
      obtain ⟨M, N, k, hMN, hM, hN⟩ := ih hane
      by_cases h6 : p ∣ 6
      · refine ⟨M, p ^ j * N, j + k, ?_, hM, ?_⟩
        · rw [hMN, mul_left_comm]
        · rw [pow_add]
          exact Nat.mul_dvd_mul (pow_dvd_pow_of_dvd h6 j) hN
      · refine ⟨p ^ j * M, N, k, ?_, ?_, hN⟩
        · rw [hMN, mul_assoc]
        · exact Nat.coprime_mul_iff_left.mpr ⟨(hp.coprime_iff_not_dvd.mpr h6).pow_left _, hM⟩

private theorem divisors_filter_coprime_six {m M N k : ℕ} (hm : m ≠ 0)
    (hMN : m = M * N) (hM : M.Coprime 6) (hN : N ∣ 6 ^ k) :
    m.divisors.filter (fun u ↦ u.Coprime 6) = M.divisors := by
  have hMne : M ≠ 0 := fun h ↦ hm (by simp [hMN, h])
  ext u
  simp only [Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hu, _⟩, hu6⟩
    have hc := (hu6.pow_right k).coprime_dvd_right hN
    exact ⟨hc.dvd_of_dvd_mul_right (hMN ▸ hu), hMne⟩
  · rintro ⟨hu, _⟩
    exact ⟨⟨hu.trans (hMN.symm ▸ dvd_mul_right M N), hm⟩, hM.coprime_dvd_left hu⟩

private theorem coprime_complement_six_split {m M N k u d : ℕ} (hMN : m = M * N)
    (hN : N ∣ 6 ^ k) (hu : u ∣ M) (hd6 : d.Coprime 6) :
    (m / u).Coprime d ↔ (M / u).Coprime d := by
  have hNc : N.Coprime d := (hd6.pow_right k).symm.coprime_dvd_left hN
  have hq : m / u = (M / u) * N := by
    rw [hMN]
    simpa only [mul_one, Nat.div_one] using (Nat.div_mul_div_comm hu (one_dvd N)).symm
  rw [hq, Nat.coprime_mul_iff_left]
  exact and_iff_left hNc

/-- A single-prime intertwining identity for a coefficient matrix implies the
level-six complementary-divisor identity after reduction of the signed weighted
sum. This algebraic statement does not identify the matrix entries with Fourier
coefficients of modular forms or the weighted sum with an analytic trace. -/
theorem cast_heckeTraceDivisorSum_of_intertwining {m d : ℕ} (hm : m ≠ 0)
    (hd : Squarefree d) (hd6 : d.Coprime 6) (B : ℤ → ℤ → ℤ)
    (h : ∀ p : ℕ, p.Prime → p.Coprime 6 → ∀ i j : ℤ,
      heckeModTwoCoeff p (fun k ↦ (B i k : ZMod 2)) j =
        heckeModTwoCoeff p (fun k ↦ (B k j : ZMod 2)) i) :
    (heckeTraceDivisorSum m (fun u ↦ B u d) : ZMod 2) =
      ∑ u ∈ m.divisors.filter (fun u ↦ u.Coprime 6),
        if (m / u).Coprime d then (B 1 ((d : ℤ) * (u : ℤ) ^ 2) : ZMod 2) else 0 := by
  obtain ⟨M, N, k, hMN, hM, hN⟩ := exists_coprime_six_split m hm
  have hMne : M ≠ 0 := fun h ↦ hm (by simp [hMN, h])
  have hB : ∀ p ∈ M.primeFactors, ∀ i j : ℤ,
      heckeModTwoCoeff p (fun k ↦ (B i k : ZMod 2)) j =
        heckeModTwoCoeff p (fun k ↦ (B k j : ZMod 2)) i := by
    intro p hp
    exact h p (Nat.prime_of_mem_primeFactors hp)
      (hM.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp))
  rw [cast_heckeTraceDivisorSum, divisors_filter_coprime_six hm hMN hM hN]
  simp only [Nat.cast_pow]
  rw [heckeBeta_divisor_duality_at_one hMne hd (fun i j ↦ (B i j : ZMod 2)) hB]
  apply sum_congr rfl
  intro u hu
  simp only [coprime_complement_six_split hMN hN (Nat.mem_divisors.mp hu).1 hd6]


private theorem heckeModTwoCoeff_zero (p : ℕ) (n : ℤ) :
    heckeModTwoCoeff p 0 n = 0 := by
  simp only [heckeModTwoCoeff, coeffAtQuotient, Pi.zero_apply, ite_self, add_zero]

private theorem heckeModTwoCoeff_eq_zero_of_nonpositive {p : ℕ} (hp : p.Prime)
    {b : ℤ → ZMod 2} (hb : ∀ n ≤ 0, b n = 0) {n : ℤ} (hn : n ≤ 0) :
    heckeModTwoCoeff p b n = 0 := by
  have hr : (0 : ℤ) < (p : ℤ) ^ 2 := pow_pos (by exact_mod_cast hp.pos) 2
  simp only [heckeModTwoCoeff, hb _ (mul_nonpos_of_nonpos_of_nonneg hn hr.le), hb _ hn,
    ite_self, zero_add, coeffAtQuotient]
  by_cases h : (p : ℤ) ^ 2 ∣ n
  · rw [ite_eq_left h]
    apply hb
    by_contra! hneg
    exact hn.not_gt (Int.ediv_mul_cancel h ▸ mul_pos hneg hr)
  · exact ite_eq_right h

/-- It suffices to check intertwining on the positive indices of a coefficient
matrix extended by zero outside them. -/
theorem cast_heckeTraceDivisorSum_of_positive_intertwining {m d : ℕ} (hm : m ≠ 0)
    (hd : Squarefree d) (hd6 : d.Coprime 6) (B : ℤ → ℤ → ℤ)
    (hleft : ∀ i j, i ≤ 0 → B i j = 0) (hright : ∀ i j, j ≤ 0 → B i j = 0)
    (h : ∀ p : ℕ, p.Prime → p.Coprime 6 → ∀ i j : ℤ, 0 < i → 0 < j →
      heckeModTwoCoeff p (fun k ↦ (B i k : ZMod 2)) j =
        heckeModTwoCoeff p (fun k ↦ (B k j : ZMod 2)) i) :
    (heckeTraceDivisorSum m (fun u ↦ B u d) : ZMod 2) =
      ∑ u ∈ m.divisors.filter (fun u ↦ u.Coprime 6),
        if (m / u).Coprime d then (B 1 ((d : ℤ) * (u : ℤ) ^ 2) : ZMod 2) else 0 := by
  apply cast_heckeTraceDivisorSum_of_intertwining hm hd hd6 B
  intro p hp hp6 i j
  obtain hi | hi := le_or_gt i 0
  · have hz : (fun k ↦ (B i k : ZMod 2)) = 0 := by ext k; simp [hleft i k hi]
    rw [hz, heckeModTwoCoeff_zero]
    exact (heckeModTwoCoeff_eq_zero_of_nonpositive hp (fun k hk ↦ by simp [hleft k j hk]) hi).symm
  · obtain hj | hj := le_or_gt j 0
    · have hz : (fun k ↦ (B k j : ZMod 2)) = 0 := by ext k; simp [hright k j hj]
      rw [hz, heckeModTwoCoeff_zero]
      exact heckeModTwoCoeff_eq_zero_of_nonpositive hp (fun k hk ↦ by simp [hright i k hk]) hj
    · exact h p hp hp6 i j hi hj

end NewmanParity
