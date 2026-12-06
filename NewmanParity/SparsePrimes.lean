module

public import NewmanParity.Partitions
public import Mathlib.NumberTheory.LSeries.PrimesInAP

/-! An increasing sequence of eligible prime discriminants with cubic gaps. -/

public section

namespace NewmanParity

/-- The progression `23 mod 24` contains a prime exceeding any given bound. -/
theorem exists_prime_discriminant_above (bound : ℕ) :
    ∃ p, bound < p ∧ p.Prime ∧ p ≡ 23 [MOD 24] :=
  Nat.forall_exists_prime_gt_and_modEq bound (by decide) (by decide)

/-- The least prime congruent to `23 mod 24` that exceeds `bound`. -/
def nextPrimeDiscriminant (bound : ℕ) : ℕ := Nat.find (exists_prime_discriminant_above bound)

theorem nextPrimeDiscriminant_spec (bound : ℕ) :
    bound < nextPrimeDiscriminant bound ∧ (nextPrimeDiscriminant bound).Prime ∧
      nextPrimeDiscriminant bound ≡ 23 [MOD 24] :=
  Nat.find_spec (exists_prime_discriminant_above bound)

theorem nextPrimeDiscriminant_least (bound : ℕ) :
    IsLeast {p | bound < p ∧ p.Prime ∧ p ≡ 23 [MOD 24]} (nextPrimeDiscriminant bound) :=
  ⟨nextPrimeDiscriminant_spec bound,
    fun _ hp => Nat.find_min' (exists_prime_discriminant_above bound) hp⟩

/-- Start with `23` and take the least eligible prime above the cube of the previous one. -/
def sparsePrimeDiscriminant : ℕ → ℕ
  | 0 => 23
  | i + 1 => nextPrimeDiscriminant (sparsePrimeDiscriminant i ^ 3)

@[simp] theorem sparsePrimeDiscriminant_zero : sparsePrimeDiscriminant 0 = 23 := by
  unfold sparsePrimeDiscriminant
  rfl

theorem sparsePrimeDiscriminant_prime (i : ℕ) : (sparsePrimeDiscriminant i).Prime := by
  cases i with
  | zero => decide
  | succ i => exact (nextPrimeDiscriminant_spec _).2.1

theorem sparsePrimeDiscriminant_modEq (i : ℕ) : sparsePrimeDiscriminant i ≡ 23 [MOD 24] := by
  cases i with
  | zero => exact Nat.ModEq.refl _
  | succ i => exact (nextPrimeDiscriminant_spec _).2.2

theorem sparsePrimeDiscriminant_cube_lt (i : ℕ) :
    sparsePrimeDiscriminant i ^ 3 < sparsePrimeDiscriminant (i + 1) :=
  (nextPrimeDiscriminant_spec _).1

/-- Admissible selections bounded by the discriminant give strictly increasing indices. -/
theorem strictMono_sparseProgressionIndex {m : ℕ → ℕ} (hm : ∀ i, Admissible (m i))
    (hsmall : ∀ i, m i < sparsePrimeDiscriminant i) :
    StrictMono (fun i => progressionIndex (sparsePrimeDiscriminant i) (m i)) := by
  apply strictMono_nat_of_lt_succ
  intro i
  exact progressionIndex_lt_of_cube_lt (sparsePrimeDiscriminant_prime i).pos
    (sparsePrimeDiscriminant_modEq i) (sparsePrimeDiscriminant_modEq (i + 1)) (hm i) (hm (i + 1))
    (hsmall i) (sparsePrimeDiscriminant_cube_lt i)

end NewmanParity
