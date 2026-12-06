import NewmanParity.ParityDegreeSelectors
import NewmanParity.PrimeProgressionEnumeration
import NewmanParity.SparsePrimeGrowth

/-!
# Sequences prescribed by the polynomial degree formulas

The index functions use the classical Hilbert class polynomial and the two
polynomial degrees, not a search for partition values of a chosen parity.
Eligible primes can be enumerated through a given bound; the cubic-gap prime
sequence gives two strictly increasing subsequences without sorting.
-/

open scoped Asymptotics

namespace NewmanParity

/-- The actual odd degree selector on eligible primes, extended by zero elsewhere. -/
noncomputable def primeOddMultiplier (D : ℕ) : ℕ :=
  if h : D.Prime ∧ D % 24 = 23 then cmOddDegreeMultiplier D h.2 h.1.squarefree else 0

/-- The actual even degree selector on eligible primes, extended by zero elsewhere. -/
noncomputable def primeEvenMultiplier (D : ℕ) : ℕ :=
  if h : D.Prime ∧ D % 24 = 23 then cmEvenDegreeCandidate D h.2 h.1.squarefree else 0

theorem primeOddMultiplier_eq {D : ℕ} (hp : D.Prime) (hD : D % 24 = 23) :
    primeOddMultiplier D = cmOddDegreeMultiplier D hD hp.squarefree := by
  rw [primeOddMultiplier, dite_eq_left (And.intro hp hD)]

theorem primeEvenMultiplier_eq {D : ℕ} (hp : D.Prime) (hD : D % 24 = 23) :
    primeEvenMultiplier D = cmEvenDegreeCandidate D hD hp.squarefree := by
  rw [primeEvenMultiplier, dite_eq_left (And.intro hp hD)]

theorem isLeast_primeOddMultiplier {D : ℕ} (hp : D.Prime) (hD : D ≡ 23 [MOD 24]) :
    IsLeast (ParityMultipliers D 1) (primeOddMultiplier D) := by
  rw [primeOddMultiplier_eq hp hD]
  exact isLeast_oddMultiplier_of_prime hp hD

theorem isLeast_primeEvenMultiplier {D : ℕ} (hp : D.Prime) (hD : D ≡ 23 [MOD 24]) :
    IsLeast (ParityMultipliers D 0) (primeEvenMultiplier D) := by
  rw [primeEvenMultiplier_eq hp hD]
  exact isLeast_evenMultiplier_of_prime hp hD

/-- The actual odd partition index associated to an eligible prime. -/
noncomputable def primeOddPartitionIndex (D : ℕ) : ℕ := progressionIndex D (primeOddMultiplier D)

/-- The actual even partition index associated to an eligible prime. -/
noncomputable def primeEvenPartitionIndex (D : ℕ) : ℕ := progressionIndex D (primeEvenMultiplier D)

theorem partitionNumber_primeOddPartitionIndex_mod_two {D : ℕ}
    (hp : D.Prime) (hD : D ≡ 23 [MOD 24]) : partitionNumber (primeOddPartitionIndex D) % 2 = 1 :=
  (mem_parityMultipliers.mp (isLeast_primeOddMultiplier hp hD).1).2

theorem partitionNumber_primeEvenPartitionIndex_mod_two {D : ℕ}
    (hp : D.Prime) (hD : D ≡ 23 [MOD 24]) : partitionNumber (primeEvenPartitionIndex D) % 2 = 0 :=
  (mem_parityMultipliers.mp (isLeast_primeEvenMultiplier hp hD).1).2

theorem squarefreeKernel_primeOddPartitionIndex {D : ℕ}
    (hp : D.Prime) (hD : D ≡ 23 [MOD 24]) :
    squarefreeKernel (24 * primeOddPartitionIndex D - 1) = D :=
  squarefreeKernel_progressionIndex hD hp.squarefree
    (mem_parityMultipliers.mp (isLeast_primeOddMultiplier hp hD).1).1

theorem squarefreeKernel_primeEvenPartitionIndex {D : ℕ}
    (hp : D.Prime) (hD : D ≡ 23 [MOD 24]) :
    squarefreeKernel (24 * primeEvenPartitionIndex D - 1) = D :=
  squarefreeKernel_progressionIndex hD hp.squarefree
    (mem_parityMultipliers.mp (isLeast_primeEvenMultiplier hp hD).1).1

/-- The complete sorted list of odd degree-selected indices through `B`. -/
noncomputable def primeOddPartitionIndicesThrough (B : ℕ) : List ℕ :=
  sortedPrimeProgressionIndicesThrough primeOddMultiplier B

/-- The complete sorted list of even degree-selected indices through `B`. -/
noncomputable def primeEvenPartitionIndicesThrough (B : ℕ) : List ℕ :=
  sortedPrimeProgressionIndicesThrough primeEvenMultiplier B

@[simp] theorem mem_primeOddPartitionIndicesThrough {B n : ℕ} :
    n ∈ primeOddPartitionIndicesThrough B ↔
      n ≤ B ∧ ∃ D, D.Prime ∧ D ≡ 23 [MOD 24] ∧ primeOddPartitionIndex D = n := by
  rw [primeOddPartitionIndicesThrough, mem_sortedPrimeProgressionIndicesThrough]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨D, hp, hD, _, h⟩
    exact ⟨D, hp, hD, h⟩
  · rintro ⟨D, hp, hD, h⟩
    exact ⟨D, hp, hD, (mem_parityMultipliers.mp (isLeast_primeOddMultiplier hp hD).1).1, h⟩

@[simp] theorem mem_primeEvenPartitionIndicesThrough {B n : ℕ} :
    n ∈ primeEvenPartitionIndicesThrough B ↔
      n ≤ B ∧ ∃ D, D.Prime ∧ D ≡ 23 [MOD 24] ∧ primeEvenPartitionIndex D = n := by
  rw [primeEvenPartitionIndicesThrough, mem_sortedPrimeProgressionIndicesThrough]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨D, hp, hD, _, h⟩
    exact ⟨D, hp, hD, h⟩
  · rintro ⟨D, hp, hD, h⟩
    exact ⟨D, hp, hD, (mem_parityMultipliers.mp (isLeast_primeEvenMultiplier hp hD).1).1, h⟩

theorem pairwise_lt_primeOddPartitionIndicesThrough (B : ℕ) :
    (primeOddPartitionIndicesThrough B).Pairwise (· < ·) :=
  pairwise_lt_sortedPrimeProgressionIndicesThrough _ _

theorem pairwise_lt_primeEvenPartitionIndicesThrough (B : ℕ) :
    (primeEvenPartitionIndicesThrough B).Pairwise (· < ·) :=
  pairwise_lt_sortedPrimeProgressionIndicesThrough _ _

/-- There are infinitely many eligible prime discriminants. -/
theorem infinite_eligiblePrimeDiscriminants :
    {D : ℕ | D.Prime ∧ D ≡ 23 [MOD 24]}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨D, hB, hp, hmod⟩ := exists_prime_discriminant_above B
  exact ⟨D, ⟨hp, hmod⟩, hB⟩

/-- The odd subsequence selected from the cubic-gap primes. -/
noncomputable def sparseOddPartitionIndex (i : ℕ) : ℕ :=
  primeOddPartitionIndex (sparsePrimeDiscriminant i)

/-- The even subsequence selected from the cubic-gap primes. -/
noncomputable def sparseEvenPartitionIndex (i : ℕ) : ℕ :=
  primeEvenPartitionIndex (sparsePrimeDiscriminant i)

theorem partitionNumber_sparseOddPartitionIndex_mod_two (i : ℕ) :
    partitionNumber (sparseOddPartitionIndex i) % 2 = 1 :=
  partitionNumber_primeOddPartitionIndex_mod_two (sparsePrimeDiscriminant_prime i)
    (sparsePrimeDiscriminant_modEq i)

theorem partitionNumber_sparseEvenPartitionIndex_mod_two (i : ℕ) :
    partitionNumber (sparseEvenPartitionIndex i) % 2 = 0 :=
  partitionNumber_primeEvenPartitionIndex_mod_two (sparsePrimeDiscriminant_prime i)
    (sparsePrimeDiscriminant_modEq i)

private theorem admissible_sparseOddMultiplier (i : ℕ) :
    Admissible (primeOddMultiplier (sparsePrimeDiscriminant i)) :=
  (mem_parityMultipliers.mp (isLeast_primeOddMultiplier (sparsePrimeDiscriminant_prime i)
    (sparsePrimeDiscriminant_modEq i)).1).1

private theorem admissible_sparseEvenMultiplier (i : ℕ) :
    Admissible (primeEvenMultiplier (sparsePrimeDiscriminant i)) :=
  (mem_parityMultipliers.mp (isLeast_primeEvenMultiplier (sparsePrimeDiscriminant_prime i)
    (sparsePrimeDiscriminant_modEq i)).1).1

theorem strictMono_sparseOddPartitionIndex : StrictMono sparseOddPartitionIndex := by
  apply strictMono_sparseProgressionIndex admissible_sparseOddMultiplier
  intro i
  have hp := sparsePrimeDiscriminant_prime i
  have hD : sparsePrimeDiscriminant i % 24 = 23 := sparsePrimeDiscriminant_modEq i
  rw [primeOddMultiplier_eq hp hD]
  exact (cmDegreeMultipliers_lt_of_prime hp hD).1

theorem strictMono_sparseEvenPartitionIndex : StrictMono sparseEvenPartitionIndex := by
  apply strictMono_sparseProgressionIndex admissible_sparseEvenMultiplier
  intro i
  have hp := sparsePrimeDiscriminant_prime i
  have hD : sparsePrimeDiscriminant i % 24 = 23 := sparsePrimeDiscriminant_modEq i
  rw [primeEvenMultiplier_eq hp hD]
  exact (cmDegreeMultipliers_lt_of_prime hp hD).2

theorem infinite_range_sparseOddPartitionIndex : (Set.range sparseOddPartitionIndex).Infinite :=
  Set.infinite_range_of_injective strictMono_sparseOddPartitionIndex.injective

theorem infinite_range_sparseEvenPartitionIndex : (Set.range sparseEvenPartitionIndex).Infinite :=
  Set.infinite_range_of_injective strictMono_sparseEvenPartitionIndex.injective

/-- Positions of the increasing odd subsequence with index at most `B`. -/
noncomputable def sparseOddPositionsThrough (B : ℕ) : Finset ℕ :=
  sparseProgressionPositionsThrough (primeOddMultiplier ∘ sparsePrimeDiscriminant) B

/-- Positions of the increasing even subsequence with index at most `B`. -/
noncomputable def sparseEvenPositionsThrough (B : ℕ) : Finset ℕ :=
  sparseProgressionPositionsThrough (primeEvenMultiplier ∘ sparsePrimeDiscriminant) B

@[simp] theorem mem_sparseOddPositionsThrough {B i : ℕ} :
    i ∈ sparseOddPositionsThrough B ↔ sparseOddPartitionIndex i ≤ B := by
  rw [sparseOddPositionsThrough, mem_sparseProgressionPositionsThrough]
  exact ⟨And.right, fun h ↦ ⟨admissible_sparseOddMultiplier i, h⟩⟩

@[simp] theorem mem_sparseEvenPositionsThrough {B i : ℕ} :
    i ∈ sparseEvenPositionsThrough B ↔ sparseEvenPartitionIndex i ≤ B := by
  rw [sparseEvenPositionsThrough, mem_sparseProgressionPositionsThrough]
  exact ⟨And.right, fun h ↦ ⟨admissible_sparseEvenMultiplier i, h⟩⟩

theorem card_sparseOddPositionsThrough_isBigO :
    (fun B : ℕ ↦ ((sparseOddPositionsThrough B).card : ℝ))
      =O[Filter.atTop] fun B : ℕ ↦ Real.log (Real.log (B : ℝ)) :=
  card_sparseProgressionPositionsThrough_isBigO _

theorem card_sparseEvenPositionsThrough_isBigO :
    (fun B : ℕ ↦ ((sparseEvenPositionsThrough B).card : ℝ))
      =O[Filter.atTop] fun B : ℕ ↦ Real.log (Real.log (B : ℝ)) :=
  card_sparseProgressionPositionsThrough_isBigO _

end NewmanParity
