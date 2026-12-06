module

public import NewmanParity.Partitions

/-! Recurrence for counting partitions with a bound on the sizes of the parts. -/

public section

namespace NewmanParity

private abbrev boundedPartitions (n k : ℕ) : Finset (Nat.Partition n) :=
  Nat.Partition.restricted n (· ≤ k)

private theorem mem_boundedPartitions {n k : ℕ} {p : Nat.Partition n} :
    p ∈ boundedPartitions n k ↔ ∀ a ∈ p.parts, a ≤ k := by
  simp [Nat.Partition.restricted]

private theorem boundedPartitions_eq_univ {n k : ℕ} (h : n ≤ k) :
    boundedPartitions n k = Finset.univ := by
  ext p
  simp only [mem_boundedPartitions, Finset.mem_univ, iff_true]
  exact fun _ ha => (Nat.Partition.le_of_mem_parts ha).trans h

private theorem card_boundedPartitions_zero (n : ℕ) :
    (boundedPartitions n 0).card = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp [boundedPartitions_eq_univ (Nat.le_refl 0)]
  | succ n =>
    have h : boundedPartitions (n + 1) 0 = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      have hz : p.parts = 0 := Multiset.eq_zero_of_forall_notMem fun _ ha =>
        (Nat.not_lt_of_ge (mem_boundedPartitions.mp hp _ ha)) (p.parts_pos ha)
      simpa [hz] using p.parts_sum
    simp [h]

private theorem card_filter_contains_max {n k : ℕ} (h : k + 1 ≤ n) :
    ((boundedPartitions n (k + 1)).filter (fun p => k + 1 ∈ p.parts)).card =
      (boundedPartitions (n - (k + 1)) (k + 1)).card := by
  let e := Nat.Partition.partitionWithPartEquiv (Nat.succ_pos k) h
  let i (p : Nat.Partition n)
      (hp : p ∈ (boundedPartitions n (k + 1)).filter (fun p => k + 1 ∈ p.parts)) :=
    e ⟨p, (Finset.mem_filter.mp hp).2⟩
  apply Finset.card_bij i
  · intro p hp
    apply mem_boundedPartitions.mpr
    intro a ha
    have ha' : a ∈ p.parts.erase (k + 1) := by
      simpa only [i, e, Nat.Partition.partitionWithPartEquiv_apply_parts] using ha
    exact mem_boundedPartitions.mp (Finset.mem_filter.mp hp).1 a
      (Multiset.erase_subset _ _ ha')
  · intro p hp q hq heq
    exact congrArg Subtype.val (e.injective heq)
  · intro q hq
    have hs : (e.symm q).1 ∈ (boundedPartitions n (k + 1)).filter (fun p => k + 1 ∈ p.parts) := by
      apply Finset.mem_filter.mpr
      refine ⟨mem_boundedPartitions.mpr ?_, (e.symm q).2⟩
      intro a ha
      have ha' : a ∈ (k + 1) ::ₘ q.parts := by
        simpa only [e, Nat.Partition.partitionWithPartEquiv_symm_apply_parts] using ha
      rcases Multiset.mem_cons.mp ha' with rfl | ha'
      · exact le_rfl
      · exact mem_boundedPartitions.mp hq a ha'
    exact ⟨(e.symm q).1, hs, e.apply_symm_apply q⟩

private theorem card_boundedPartitions_succ (n k : ℕ) :
    (boundedPartitions n (k + 1)).card = (boundedPartitions n k).card +
      if k + 1 ≤ n then (boundedPartitions (n - (k + 1)) (k + 1)).card else 0 := by
  by_cases h : k + 1 ≤ n
  · rw [ite_eq_left h, ← card_filter_contains_max h]
    have hs : (boundedPartitions n (k + 1)).filter (fun p => k + 1 ∉ p.parts) =
        boundedPartitions n k := by
      ext p
      simp only [Finset.mem_filter, mem_boundedPartitions]
      constructor
      · rintro ⟨hp, hnot⟩ a ha
        have hne : a ≠ k + 1 := fun heq => hnot (heq ▸ ha)
        exact Nat.le_of_lt_succ (lt_of_le_of_ne (hp a ha) hne)
      · intro hp
        exact ⟨fun _ ha => (hp _ ha).trans (Nat.le_succ k), fun ha =>
          (Nat.not_succ_le_self k) (hp _ ha)⟩
    rw [← hs]
    exact (Finset.card_filter_add_card_filter_not (s := boundedPartitions n (k + 1))
      (fun p => k + 1 ∈ p.parts)).symm.trans (Nat.add_comm _ _)
  · have hk : n ≤ k := by omega
    simp [h, boundedPartitions_eq_univ hk, boundedPartitions_eq_univ (hk.trans (Nat.le_succ k))]

/-- Count partitions of `n` with all parts at most `k`, by splitting on the presence of `k`. -/
def partitionCountUpTo (k n : ℕ) : ℕ :=
  match k with
  | 0 => if n = 0 then 1 else 0
  | k + 1 => partitionCountUpTo k n +
      if k + 1 ≤ n then partitionCountUpTo (k + 1) (n - (k + 1)) else 0
termination_by (n, k)

theorem partitionCountUpTo_zero (n : ℕ) :
    partitionCountUpTo 0 n = if n = 0 then 1 else 0 := by
  rw [partitionCountUpTo]

theorem partitionCountUpTo_succ (k n : ℕ) :
    partitionCountUpTo (k + 1) n = partitionCountUpTo k n +
      if k + 1 ≤ n then partitionCountUpTo (k + 1) (n - (k + 1)) else 0 := by
  rw [partitionCountUpTo]

private theorem partitionCountUpTo_eq_card (k n : ℕ) :
    partitionCountUpTo k n = (boundedPartitions n k).card := by
  induction n using Nat.strong_induction_on generalizing k with
  | ind n ih =>
    induction k with
    | zero => rw [partitionCountUpTo, card_boundedPartitions_zero]
    | succ k hk =>
      rw [partitionCountUpTo, card_boundedPartitions_succ, hk]
      split
      · rename_i h
        rw [ih _ (by omega)]
      · rfl

/-- The bound has no effect once it reaches the integer being partitioned. -/
theorem partitionCountUpTo_eq_partitionNumber_of_le {k n : ℕ} (h : n ≤ k) :
    partitionCountUpTo k n = partitionNumber n := by
  rw [partitionCountUpTo_eq_card, boundedPartitions_eq_univ h, partitionNumber_def]
  exact Finset.card_univ

/-- The recursion with bound `n` counts all partitions of `n`. -/
theorem partitionCountUpTo_self (n : ℕ) : partitionCountUpTo n n = partitionNumber n :=
  partitionCountUpTo_eq_partitionNumber_of_le le_rfl

private def extendPartitionRow (k : ℕ) (prev : Array ℕ) : ℕ → Array ℕ
  | 0 => #[]
  | n + 1 =>
    let row := extendPartitionRow k prev n
    row.push (prev[n]?.getD 0 + if k + 1 ≤ n then row[n - (k + 1)]?.getD 0 else 0)

private theorem size_extendPartitionRow (k : ℕ) (prev : Array ℕ) (length : ℕ) :
    (extendPartitionRow k prev length).size = length := by
  induction length with
  | zero => rfl
  | succ length ih => simp [extendPartitionRow, ih]

private theorem lookup_extendPartitionRow (k : ℕ) (prev : Array ℕ) (length : ℕ)
    (hprev : ∀ i < length, prev[i]? = some (partitionCountUpTo k i)) :
    ∀ i < length, (extendPartitionRow k prev length)[i]? = some (partitionCountUpTo (k + 1) i) := by
  induction length with
  | zero => omega
  | succ length ih =>
    intro i hi
    have hold := ih fun j hj => hprev j (by omega)
    rw [extendPartitionRow, Array.getElem?_push, size_extendPartitionRow]
    by_cases he : i = length
    · subst i
      rw [ite_eq_left rfl, hprev length (by omega), Option.getD_some, partitionCountUpTo]
      by_cases h : k + 1 ≤ length
      · simp [h, hold (length - (k + 1)) (by omega)]
      · simp [h]
    · rw [ite_eq_right he]
      exact hold i (by omega)

private def partitionRow (length : ℕ) : ℕ → Array ℕ
  | 0 => Array.ofFn (fun i : Fin length => if i.val = 0 then 1 else 0)
  | k + 1 => extendPartitionRow k (partitionRow length k) length

private theorem lookup_partitionRow (length k i : ℕ) (hi : i < length) :
    (partitionRow length k)[i]? = some (partitionCountUpTo k i) := by
  induction k generalizing i with
  | zero => simp [partitionRow, hi, partitionCountUpTo]
  | succ k ih => exact lookup_extendPartitionRow k _ length ih i hi

/-- Count partitions by tabulating the part-bound recurrence in arrays. -/
def partitionCount (n : ℕ) : ℕ := (partitionRow (n + 1) n)[n]?.getD 0

theorem partitionCount_eq_partitionNumber (n : ℕ) : partitionCount n = partitionNumber n := by
  unfold partitionCount
  rw [lookup_partitionRow _ _ _ (Nat.lt_succ_self n), Option.getD_some, partitionCountUpTo_self]

theorem partitionNumber_two : partitionNumber 2 = 2 := by
  rw [← partitionCount_eq_partitionNumber]
  decide +kernel

theorem partitionNumber_three : partitionNumber 3 = 3 := by
  rw [← partitionCount_eq_partitionNumber]
  decide +kernel

theorem partitionNumber_twentyFour : partitionNumber 24 = 1575 := by
  rw [← partitionCount_eq_partitionNumber]
  decide +kernel

theorem partitionNumber_fortySeven : partitionNumber 47 = 124754 := by
  rw [← partitionCount_eq_partitionNumber]
  decide +kernel

theorem partitionNumber_fortyNine : partitionNumber 49 = 173525 := by
  rw [← partitionCount_eq_partitionNumber]
  decide +kernel

theorem partitionNumber_seventyFour : partitionNumber 74 = 7089500 := by
  rw [← partitionCount_eq_partitionNumber]
  decide +kernel

theorem partitionNumber_ninetyNine : partitionNumber 99 = 169229875 := by
  rw [← partitionCount_eq_partitionNumber]
  decide +kernel

end NewmanParity
