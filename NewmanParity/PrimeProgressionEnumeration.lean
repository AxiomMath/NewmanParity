module

public import NewmanParity.Partitions
public import Mathlib.Data.Finset.Sort

/-! Recovering a square-free discriminant and bounding finite enumerations. -/

public section

namespace NewmanParity

/-- The product of the primes having odd valuation in a positive integer. -/
def squarefreeKernel (n : ℕ) : ℕ :=
  n.factorization.prod (fun p a ↦ p ^ (a % 2))

/-- A positive square-free factor is unchanged by attaching a nonzero square. -/
theorem squarefreeKernel_mul_sq {D m : ℕ} (hD : Squarefree D) (hm : m ≠ 0) :
    squarefreeKernel (D * m ^ 2) = D := by
  have hf : ((D * m ^ 2).factorization.mapRange (fun a ↦ a % 2) (by decide)) =
      D.factorization := by
    ext p
    rw [Finsupp.mapRange_apply, Nat.factorization_mul hD.ne_zero (pow_ne_zero _ hm),
      Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul]
    have := hD.natFactorization_le_one p
    omega
  rw [squarefreeKernel, ← Finsupp.prod_mapRange_index (f := fun a : ℕ ↦ a % 2)
    (hf := by decide) (h := (· ^ ·)) (fun p ↦ pow_zero p), hf,
    Nat.prod_factorization_pow_eq_self hD.ne_zero]

/-- The progression index itself determines the square-free discriminant. -/
theorem squarefreeKernel_progressionIndex {D m : ℕ} (hD : D ≡ 23 [MOD 24])
    (hsq : Squarefree D) (hm : Admissible m) :
    squarefreeKernel (24 * progressionIndex D m - 1) = D := by
  rw [mul_progressionIndex hD hm, Nat.add_sub_cancel]
  exact squarefreeKernel_mul_sq hsq hm.pos.ne'

/-- Enumerate the selected indices up to `B` by testing the eligible primes bounded by `24B-1`. -/
def primeProgressionIndicesThrough (m : ℕ → ℕ) (B : ℕ) : Finset ℕ :=
  (((Finset.range (24 * B)).filter (fun D ↦
    D.Prime ∧ D % 24 = 23 ∧ Admissible (m D) ∧ progressionIndex D (m D) ≤ B)).image
      (fun D ↦ progressionIndex D (m D)))

@[simp] theorem mem_primeProgressionIndicesThrough {m : ℕ → ℕ} {B n : ℕ} :
    n ∈ primeProgressionIndicesThrough m B ↔
      n ≤ B ∧ ∃ D, D.Prime ∧ D % 24 = 23 ∧ Admissible (m D) ∧
        progressionIndex D (m D) = n := by
  simp only [primeProgressionIndicesThrough, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨D, ⟨_, hp, hD, hm, hB⟩, rfl⟩
    exact ⟨hB, D, hp, hD, hm, rfl⟩
  · rintro ⟨hB, D, hp, hD, hm, rfl⟩
    have h := discriminant_le_index_bound (D := D) (show D ≡ 23 [MOD 24] from hD) hm
    exact ⟨D, ⟨by omega, hp, hD, hm, hB⟩, rfl⟩

/-- The same finite enumeration in increasing order. -/
def sortedPrimeProgressionIndicesThrough (m : ℕ → ℕ) (B : ℕ) : List ℕ :=
  (primeProgressionIndicesThrough m B).sort (· ≤ ·)

@[simp] theorem mem_sortedPrimeProgressionIndicesThrough {m : ℕ → ℕ} {B n : ℕ} :
    n ∈ sortedPrimeProgressionIndicesThrough m B ↔
      n ≤ B ∧ ∃ D, D.Prime ∧ D % 24 = 23 ∧ Admissible (m D) ∧
        progressionIndex D (m D) = n := by
  rw [sortedPrimeProgressionIndicesThrough, Finset.mem_sort, mem_primeProgressionIndicesThrough]

theorem pairwise_lt_sortedPrimeProgressionIndicesThrough (m : ℕ → ℕ) (B : ℕ) :
    (sortedPrimeProgressionIndicesThrough m B).Pairwise (· < ·) := by
  let I := primeProgressionIndicesThrough m B
  change (I.sort (· ≤ ·)).Pairwise (· < ·)
  have h := (I.pairwise_sort (· ≤ ·)).and (I.sort_nodup (· ≤ ·))
  exact h.imp (fun ⟨hle, hne⟩ ↦ lt_of_le_of_ne hle hne)

end NewmanParity
