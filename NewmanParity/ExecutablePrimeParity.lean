import NewmanParity.CMEffectiveClassPolynomial
import NewmanParity.ExecutableDegreeSelectors
import NewmanParity.PrimeParitySequences

/-!
# Executable prime selectors, finite lists, and sparse sequences

The input is the genuine integral Hilbert class polynomial. The algorithm
computes binary polynomial degrees, not the parity of candidate partitions.
The returned indices are the same as those in the leastness and growth theorems.
-/

open scoped Asymptotics

namespace NewmanParity

/-- Compute both prime parity multipliers from one integer coefficient list. -/
def executablePrimeParityMultipliers (D : ℕ) : ℕ × ℕ :=
  if h : D.Prime ∧ D % 24 = 23 then
    parityDegreeGapsFromCoefficients (cmHilbertClassCoefficients D h.2 h.1.squarefree)
  else (0, 0)

/-- The executable pair is exactly the pair of classical polynomial selectors. -/
theorem executablePrimeParityMultipliers_eq (D : ℕ) :
    executablePrimeParityMultipliers D = (primeOddMultiplier D, primeEvenMultiplier D) := by
  unfold executablePrimeParityMultipliers primeOddMultiplier primeEvenMultiplier
  by_cases h : D.Prime ∧ D % 24 = 23
  · simp only [dite_eq_left h]
    exact parityDegreeGapsFromHilbertCoefficients_eq h.2 h.1.squarefree
      (getD_cmHilbertClassCoefficients_eq D h.2 h.1.squarefree)
  · simp only [dite_eq_right h]

/-- Compute the odd multiplier without a parity search. -/
def executablePrimeOddMultiplier (D : ℕ) : ℕ := (executablePrimeParityMultipliers D).1

/-- Compute the even multiplier without a parity search. -/
def executablePrimeEvenMultiplier (D : ℕ) : ℕ := (executablePrimeParityMultipliers D).2

theorem executablePrimeOddMultiplier_eq : executablePrimeOddMultiplier = primeOddMultiplier :=
  funext fun D ↦ congrArg Prod.fst (executablePrimeParityMultipliers_eq D)

theorem executablePrimeEvenMultiplier_eq : executablePrimeEvenMultiplier = primeEvenMultiplier :=
  funext fun D ↦ congrArg Prod.snd (executablePrimeParityMultipliers_eq D)

theorem isLeast_executablePrimeOddMultiplier {D : ℕ} (hp : D.Prime) (hD : D ≡ 23 [MOD 24]) :
    IsLeast (ParityMultipliers D 1) (executablePrimeOddMultiplier D) := by
  rw [executablePrimeOddMultiplier_eq]
  exact isLeast_primeOddMultiplier hp hD

theorem isLeast_executablePrimeEvenMultiplier {D : ℕ} (hp : D.Prime) (hD : D ≡ 23 [MOD 24]) :
    IsLeast (ParityMultipliers D 0) (executablePrimeEvenMultiplier D) := by
  rw [executablePrimeEvenMultiplier_eq]
  exact isLeast_primeEvenMultiplier hp hD

/-- The executable odd index for an eligible prime. -/
def executablePrimeOddPartitionIndex (D : ℕ) : ℕ :=
  progressionIndex D (executablePrimeOddMultiplier D)

/-- The executable even index for an eligible prime. -/
def executablePrimeEvenPartitionIndex (D : ℕ) : ℕ :=
  progressionIndex D (executablePrimeEvenMultiplier D)

theorem executablePrimeOddPartitionIndex_eq :
    executablePrimeOddPartitionIndex = primeOddPartitionIndex := by
  unfold executablePrimeOddPartitionIndex primeOddPartitionIndex
  rw [executablePrimeOddMultiplier_eq]

theorem executablePrimeEvenPartitionIndex_eq :
    executablePrimeEvenPartitionIndex = primeEvenPartitionIndex := by
  unfold executablePrimeEvenPartitionIndex primeEvenPartitionIndex
  rw [executablePrimeEvenMultiplier_eq]

theorem partitionNumber_executablePrimeOddPartitionIndex_mod_two {D : ℕ} (hp : D.Prime)
    (hD : D ≡ 23 [MOD 24]) : partitionNumber (executablePrimeOddPartitionIndex D) % 2 = 1 := by
  rw [executablePrimeOddPartitionIndex_eq]
  exact partitionNumber_primeOddPartitionIndex_mod_two hp hD

theorem partitionNumber_executablePrimeEvenPartitionIndex_mod_two {D : ℕ} (hp : D.Prime)
    (hD : D ≡ 23 [MOD 24]) : partitionNumber (executablePrimeEvenPartitionIndex D) % 2 = 0 := by
  rw [executablePrimeEvenPartitionIndex_eq]
  exact partitionNumber_primeEvenPartitionIndex_mod_two hp hD

theorem squarefreeKernel_executablePrimeOddPartitionIndex {D : ℕ} (hp : D.Prime)
    (hD : D ≡ 23 [MOD 24]) :
    squarefreeKernel (24 * executablePrimeOddPartitionIndex D - 1) = D := by
  rw [executablePrimeOddPartitionIndex_eq]
  exact squarefreeKernel_primeOddPartitionIndex hp hD

theorem squarefreeKernel_executablePrimeEvenPartitionIndex {D : ℕ} (hp : D.Prime)
    (hD : D ≡ 23 [MOD 24]) :
    squarefreeKernel (24 * executablePrimeEvenPartitionIndex D - 1) = D := by
  rw [executablePrimeEvenPartitionIndex_eq]
  exact squarefreeKernel_primeEvenPartitionIndex hp hD

/-- List all odd degree-selected indices at most `B`, in increasing order. -/
def executablePrimeOddPartitionIndicesThrough (B : ℕ) : List ℕ :=
  sortedPrimeProgressionIndicesThrough executablePrimeOddMultiplier B

/-- List all even degree-selected indices at most `B`, in increasing order. -/
def executablePrimeEvenPartitionIndicesThrough (B : ℕ) : List ℕ :=
  sortedPrimeProgressionIndicesThrough executablePrimeEvenMultiplier B

theorem executablePrimeOddPartitionIndicesThrough_eq :
    executablePrimeOddPartitionIndicesThrough = primeOddPartitionIndicesThrough := by
  unfold executablePrimeOddPartitionIndicesThrough primeOddPartitionIndicesThrough
  rw [executablePrimeOddMultiplier_eq]

theorem executablePrimeEvenPartitionIndicesThrough_eq :
    executablePrimeEvenPartitionIndicesThrough = primeEvenPartitionIndicesThrough := by
  unfold executablePrimeEvenPartitionIndicesThrough primeEvenPartitionIndicesThrough
  rw [executablePrimeEvenMultiplier_eq]

@[simp] theorem mem_executablePrimeOddPartitionIndicesThrough {B n : ℕ} :
    n ∈ executablePrimeOddPartitionIndicesThrough B ↔
      n ≤ B ∧ ∃ D, D.Prime ∧ D ≡ 23 [MOD 24] ∧ executablePrimeOddPartitionIndex D = n := by
  rw [executablePrimeOddPartitionIndicesThrough_eq, executablePrimeOddPartitionIndex_eq]
  exact mem_primeOddPartitionIndicesThrough

@[simp] theorem mem_executablePrimeEvenPartitionIndicesThrough {B n : ℕ} :
    n ∈ executablePrimeEvenPartitionIndicesThrough B ↔
      n ≤ B ∧ ∃ D, D.Prime ∧ D ≡ 23 [MOD 24] ∧ executablePrimeEvenPartitionIndex D = n := by
  rw [executablePrimeEvenPartitionIndicesThrough_eq, executablePrimeEvenPartitionIndex_eq]
  exact mem_primeEvenPartitionIndicesThrough

theorem pairwise_lt_executablePrimeOddPartitionIndicesThrough (B : ℕ) :
    (executablePrimeOddPartitionIndicesThrough B).Pairwise (· < ·) := by
  rw [executablePrimeOddPartitionIndicesThrough_eq]
  exact pairwise_lt_primeOddPartitionIndicesThrough B

theorem pairwise_lt_executablePrimeEvenPartitionIndicesThrough (B : ℕ) :
    (executablePrimeEvenPartitionIndicesThrough B).Pairwise (· < ·) := by
  rw [executablePrimeEvenPartitionIndicesThrough_eq]
  exact pairwise_lt_primeEvenPartitionIndicesThrough B

/-- The computable strictly increasing subsequence of odd partition values. -/
def executableSparseOddPartitionIndex (i : ℕ) : ℕ :=
  executablePrimeOddPartitionIndex (sparsePrimeDiscriminant i)

/-- The computable strictly increasing subsequence of even partition values. -/
def executableSparseEvenPartitionIndex (i : ℕ) : ℕ :=
  executablePrimeEvenPartitionIndex (sparsePrimeDiscriminant i)

theorem executableSparseOddPartitionIndex_eq :
    executableSparseOddPartitionIndex = sparseOddPartitionIndex := by
  unfold executableSparseOddPartitionIndex sparseOddPartitionIndex
  rw [executablePrimeOddPartitionIndex_eq]

theorem executableSparseEvenPartitionIndex_eq :
    executableSparseEvenPartitionIndex = sparseEvenPartitionIndex := by
  unfold executableSparseEvenPartitionIndex sparseEvenPartitionIndex
  rw [executablePrimeEvenPartitionIndex_eq]

theorem strictMono_executableSparseOddPartitionIndex :
    StrictMono executableSparseOddPartitionIndex := by
  rw [executableSparseOddPartitionIndex_eq]
  exact strictMono_sparseOddPartitionIndex

theorem strictMono_executableSparseEvenPartitionIndex :
    StrictMono executableSparseEvenPartitionIndex := by
  rw [executableSparseEvenPartitionIndex_eq]
  exact strictMono_sparseEvenPartitionIndex

theorem partitionNumber_executableSparseOddPartitionIndex_mod_two (i : ℕ) :
    partitionNumber (executableSparseOddPartitionIndex i) % 2 = 1 := by
  rw [executableSparseOddPartitionIndex_eq]
  exact partitionNumber_sparseOddPartitionIndex_mod_two i

theorem partitionNumber_executableSparseEvenPartitionIndex_mod_two (i : ℕ) :
    partitionNumber (executableSparseEvenPartitionIndex i) % 2 = 0 := by
  rw [executableSparseEvenPartitionIndex_eq]
  exact partitionNumber_sparseEvenPartitionIndex_mod_two i

/-- Positions of the executable odd subsequence through the bound `B`. -/
def executableSparseOddPositionsThrough (B : ℕ) : Finset ℕ :=
  sparseProgressionPositionsThrough (executablePrimeOddMultiplier ∘ sparsePrimeDiscriminant) B

/-- Positions of the executable even subsequence through the bound `B`. -/
def executableSparseEvenPositionsThrough (B : ℕ) : Finset ℕ :=
  sparseProgressionPositionsThrough (executablePrimeEvenMultiplier ∘ sparsePrimeDiscriminant) B

theorem executableSparseOddPositionsThrough_eq :
    executableSparseOddPositionsThrough = sparseOddPositionsThrough := by
  unfold executableSparseOddPositionsThrough sparseOddPositionsThrough
  rw [executablePrimeOddMultiplier_eq]

theorem executableSparseEvenPositionsThrough_eq :
    executableSparseEvenPositionsThrough = sparseEvenPositionsThrough := by
  unfold executableSparseEvenPositionsThrough sparseEvenPositionsThrough
  rw [executablePrimeEvenMultiplier_eq]

@[simp] theorem mem_executableSparseOddPositionsThrough {B i : ℕ} :
    i ∈ executableSparseOddPositionsThrough B ↔ executableSparseOddPartitionIndex i ≤ B := by
  rw [executableSparseOddPositionsThrough_eq, executableSparseOddPartitionIndex_eq]
  exact mem_sparseOddPositionsThrough

@[simp] theorem mem_executableSparseEvenPositionsThrough {B i : ℕ} :
    i ∈ executableSparseEvenPositionsThrough B ↔ executableSparseEvenPartitionIndex i ≤ B := by
  rw [executableSparseEvenPositionsThrough_eq, executableSparseEvenPartitionIndex_eq]
  exact mem_sparseEvenPositionsThrough

theorem card_executableSparseOddPositionsThrough_isBigO :
    (fun B : ℕ ↦ ((executableSparseOddPositionsThrough B).card : ℝ))
      =O[Filter.atTop] fun B : ℕ ↦ Real.log (Real.log (B : ℝ)) := by
  rw [executableSparseOddPositionsThrough_eq]
  exact card_sparseOddPositionsThrough_isBigO

theorem card_executableSparseEvenPositionsThrough_isBigO :
    (fun B : ℕ ↦ ((executableSparseEvenPositionsThrough B).card : ℝ))
      =O[Filter.atTop] fun B : ℕ ↦ Real.log (Real.log (B : ℝ)) := by
  rw [executableSparseEvenPositionsThrough_eq]
  exact card_sparseEvenPositionsThrough_isBigO

end NewmanParity
