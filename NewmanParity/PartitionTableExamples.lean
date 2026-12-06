module

public import NewmanParity.PartitionParityCertificate
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-! The three larger prime progression examples, certified by direct partition parity. -/

public section

namespace NewmanParity

private theorem least_of_parity_one {D residue : ℕ}
    (h : partitionNumber (progressionIndex D 1) % 2 = residue) :
    IsLeast (ParityMultipliers D residue) 1 :=
  ⟨mem_parityMultipliers.mpr ⟨by decide, h⟩, fun _ hm ↦ (mem_parityMultipliers.mp hm).1.pos⟩

private theorem admissible_lt_thirteen {m : ℕ} (hm : Admissible m) (hlt : m < 13) :
    m = 1 ∨ m = 5 ∨ m = 7 ∨ m = 11 := by
  have hp := hm.pos
  interval_cases m <;> first | decide | exact False.elim ((by decide : ¬ Admissible _) hm)

/-- The least odd multiplier for `D = 167`. -/
theorem firstOdd_167 : IsLeast (ParityMultipliers 167 1) 1 := by
  apply least_of_parity_one
  simpa [progressionIndex_def] using partitionParities_167.1

/-- The least even multiplier for `D = 167`. -/
theorem firstEven_167 : IsLeast (ParityMultipliers 167 0) 5 := by
  constructor
  · rw [mem_parityMultipliers]
    exact ⟨by decide, by simpa [progressionIndex_def] using partitionParities_167.2⟩
  · intro m hm
    by_contra! h
    obtain ⟨ha, hp⟩ := mem_parityMultipliers.mp hm
    have h1 : m = 1 := by
      rcases admissible_lt_thirteen ha (by omega) with h' | h' | h' | h' <;> omega
    subst m
    have ho := partitionParities_167.1
    norm_num [progressionIndex_def] at hp
    omega

/-- The least odd multiplier for `D = 311`. -/
theorem firstOdd_311 : IsLeast (ParityMultipliers 311 1) 1 := by
  apply least_of_parity_one
  simpa [progressionIndex_def] using partitionParities_311.1

/-- The least even multiplier for `D = 311`. -/
theorem firstEven_311 : IsLeast (ParityMultipliers 311 0) 11 := by
  obtain ⟨h13, h324, h635, h1568⟩ := partitionParities_311
  constructor
  · rw [mem_parityMultipliers]
    exact ⟨by decide, by simpa [progressionIndex_def] using h1568⟩
  · intro m hm
    by_contra! h
    obtain ⟨ha, hp⟩ := mem_parityMultipliers.mp hm
    rcases admissible_lt_thirteen ha (by omega) with rfl | rfl | rfl | rfl <;>
      norm_num [progressionIndex_def] at hp <;> omega

/-- The least odd multiplier for `D = 359`. -/
theorem firstOdd_359 : IsLeast (ParityMultipliers 359 1) 13 := by
  obtain ⟨h15, h374, h733, h1810, h2528⟩ := partitionParities_359
  constructor
  · rw [mem_parityMultipliers]
    exact ⟨by decide, by simpa [progressionIndex_def] using h2528⟩
  · intro m hm
    by_contra! h
    obtain ⟨ha, hp⟩ := mem_parityMultipliers.mp hm
    rcases admissible_lt_thirteen ha h with rfl | rfl | rfl | rfl <;>
      norm_num [progressionIndex_def] at hp <;> omega

/-- The least even multiplier for `D = 359`. -/
theorem firstEven_359 : IsLeast (ParityMultipliers 359 0) 1 := by
  apply least_of_parity_one
  simpa [progressionIndex_def] using partitionParities_359.1

/-- The actual indices obtained from the least multipliers in the three larger rows. -/
theorem progressionIndices_last_three_examples :
    progressionIndex 167 1 = 7 ∧ progressionIndex 167 5 = 174 ∧
      progressionIndex 311 1 = 13 ∧ progressionIndex 311 11 = 1568 ∧
      progressionIndex 359 13 = 2528 ∧ progressionIndex 359 1 = 15 := by
  norm_num [progressionIndex_def]

end NewmanParity
