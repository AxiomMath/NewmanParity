module

public import NewmanParity.PartitionParityCertificate
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# The first sorted prime-progression indices

These finite examples certify the least **indices**, not the multipliers. The
bound on the indices first reduces the possible multipliers to `1` and `5`.
The latter is not a new least index, as it can only occur for `D = 23`.
-/

public section

namespace NewmanParity

private theorem least_prime_index_through35_multiplier_one {D m : ℕ}
    (hD : D ≡ 23 [MOD 24]) {r : ℕ} (hm : IsLeast (ParityMultipliers D r) m)
    (hn : progressionIndex D m ≤ 35) : m = 1 := by
  obtain ⟨hadm, hparity⟩ := mem_parityMultipliers.mp hm.1
  have he := mul_progressionIndex hD hadm
  have hDmod : D % 24 = 23 := hD
  have h23 : 23 ≤ D := by omega
  have hm6 : m ≤ 6 := by
    by_contra! h
    have hh : 23 * 7 ^ 2 ≤ D * m ^ 2 := Nat.mul_le_mul h23 (Nat.pow_le_pow_left h 2)
    omega
  have hp := hadm.pos
  have hm' : m = 1 ∨ m = 5 := by
    interval_cases m <;> first | decide | exact False.elim (by revert hadm; decide)
  rcases hm' with rfl | rfl
  · rfl
  · norm_num at he
    have hDeq : D = 23 := by omega
    subst D
    have hr : r = 1 := by
      rw [show progressionIndex 23 5 = 24 by norm_num [progressionIndex_def],
        partitionParities_through35 24 (by decide)] at hparity
      omega
    rw [hr] at hm
    have hone : 1 ∈ ParityMultipliers 23 1 := by
      apply mem_parityMultipliers.mpr
      refine ⟨by decide, ?_⟩
      norm_num [progressionIndex_def]
    have h := hm.2 hone
    omega

private theorem leastPrimeIndex_through35_iff {r n : ℕ} (hn : n ≤ 35) :
    (∃ D m : ℕ, D.Prime ∧ D ≡ 23 [MOD 24] ∧ IsLeast (ParityMultipliers D r) m ∧
      progressionIndex D m = n) ↔ (24 * n - 1).Prime ∧ partitionNumber n % 2 = r := by
  constructor
  · rintro ⟨D, m, hdp, hD, hm, rfl⟩
    obtain rfl := least_prime_index_through35_multiplier_one hD hm hn
    have h := mul_progressionIndex hD (show Admissible 1 by decide)
    have he : 24 * progressionIndex D 1 - 1 = D := by
      norm_num at h
      omega
    exact ⟨by simpa only [he] using hdp, (mem_parityMultipliers.mp hm.1).2⟩
  · rintro ⟨hdp, hr⟩
    have hn0 : n ≠ 0 := by
      rintro rfl
      exact hdp.ne_zero (by decide)
    have hD : 24 * n - 1 ≡ 23 [MOD 24] := by
      change (24 * n - 1) % 24 = 23
      omega
    have h := mul_progressionIndex hD (show Admissible 1 by decide)
    have he : progressionIndex (24 * n - 1) 1 = n := by
      norm_num at h
      omega
    refine ⟨24 * n - 1, 1, hdp, hD, ⟨mem_parityMultipliers.mpr ⟨by decide, ?_⟩, ?_⟩, he⟩
    · rwa [he]
    · intro m hm
      exact (mem_parityMultipliers.mp hm).1.pos

private theorem oddPrimeIndex36 (n : Fin 36) :
    ((24 * n.val - 1).Prime ∧ partitionNumber n % 2 = 1) ↔
      n.val ∈ ([1, 3, 7, 13, 16, 18, 20, 35] : List ℕ) := by
  rw [partitionParities_through35 _ (by omega)]
  have h : ∀ i : Fin 36,
    ((24 * i.val - 1).Prime ∧ 59876743245 / 2 ^ (35 - i.val) % 2 = 1) ↔
      i.val ∈ ([1, 3, 7, 13, 16, 18, 20, 35] : List ℕ) := by decide +kernel
  exact h n

private theorem evenPrimeIndex28 (n : Fin 28) :
    ((24 * n.val - 1).Prime ∧ partitionNumber n % 2 = 0) ↔
      n.val ∈ ([2, 8, 10, 11, 15, 21, 25, 27] : List ℕ) := by
  rw [partitionParities_through35 _ (by omega)]
  have h : ∀ i : Fin 28,
    ((24 * i.val - 1).Prime ∧ 59876743245 / 2 ^ (35 - i.val) % 2 = 0) ↔
      i.val ∈ ([2, 8, 10, 11, 15, 21, 25, 27] : List ℕ) := by decide +kernel
  exact h n

/-- All least odd indices through `35` for prime discriminants in the prescribed progression. -/
theorem leastOddPrimeIndices_through35 (n : ℕ) (hn : n ≤ 35) :
    (∃ D m : ℕ, D.Prime ∧ D ≡ 23 [MOD 24] ∧ IsLeast (ParityMultipliers D 1) m ∧
      progressionIndex D m = n) ↔ n ∈ ([1, 3, 7, 13, 16, 18, 20, 35] : List ℕ) :=
  (leastPrimeIndex_through35_iff hn).trans (oddPrimeIndex36 ⟨n, by omega⟩)

/-- All least even indices through `27` for prime discriminants in the prescribed progression. -/
theorem leastEvenPrimeIndices_through27 (n : ℕ) (hn : n ≤ 27) :
    (∃ D m : ℕ, D.Prime ∧ D ≡ 23 [MOD 24] ∧ IsLeast (ParityMultipliers D 0) m ∧
      progressionIndex D m = n) ↔ n ∈ ([2, 8, 10, 11, 15, 21, 25, 27] : List ℕ) :=
  (leastPrimeIndex_through35_iff (by omega)).trans (evenPrimeIndex28 ⟨n, by omega⟩)

end NewmanParity
