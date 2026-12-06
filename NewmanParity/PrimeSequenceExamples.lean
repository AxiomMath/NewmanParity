import NewmanParity.PrimeParitySequences
import NewmanParity.SortedPartitionExamples
import Mathlib.Data.List.Sort

/-!
# The first terms of the sorted prime sequences

The finite least-index certificates give the same increasing lists as
sorting the indices selected by the classical polynomial formulas.
-/

namespace NewmanParity

/-- The complete odd sequence prefix through index 35. -/
theorem primeOddPartitionIndicesThrough_35 :
    primeOddPartitionIndicesThrough 35 = [1, 3, 7, 13, 16, 18, 20, 35] := by
  refine List.Pairwise.eq_of_mem_iff (pairwise_lt_primeOddPartitionIndicesThrough 35)
    (by decide) fun n ↦ ?_
  rw [mem_primeOddPartitionIndicesThrough]
  constructor
  · rintro ⟨hn, D, hp, hD, hi⟩
    exact (leastOddPrimeIndices_through35 n hn).mp
      ⟨D, primeOddMultiplier D, hp, hD, isLeast_primeOddMultiplier hp hD, hi⟩
  · intro h
    have hn : n ≤ 35 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      omega
    obtain ⟨D, m, hp, hD, hm, hi⟩ := (leastOddPrimeIndices_through35 n hn).mpr h
    have he := hm.unique (isLeast_primeOddMultiplier hp hD)
    exact ⟨hn, D, hp, hD, by simpa only [primeOddPartitionIndex, ← he] using hi⟩

/-- The complete even sequence prefix through index 27. -/
theorem primeEvenPartitionIndicesThrough_27 :
    primeEvenPartitionIndicesThrough 27 = [2, 8, 10, 11, 15, 21, 25, 27] := by
  refine List.Pairwise.eq_of_mem_iff (pairwise_lt_primeEvenPartitionIndicesThrough 27)
    (by decide) fun n ↦ ?_
  rw [mem_primeEvenPartitionIndicesThrough]
  constructor
  · rintro ⟨hn, D, hp, hD, hi⟩
    exact (leastEvenPrimeIndices_through27 n hn).mp
      ⟨D, primeEvenMultiplier D, hp, hD, isLeast_primeEvenMultiplier hp hD, hi⟩
  · intro h
    have hn : n ≤ 27 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      omega
    obtain ⟨D, m, hp, hD, hm, hi⟩ := (leastEvenPrimeIndices_through27 n hn).mpr h
    have he := hm.unique (isLeast_primeEvenMultiplier hp hD)
    exact ⟨hn, D, hp, hD, by simpa only [primeEvenPartitionIndex, ← he] using hi⟩

end NewmanParity
