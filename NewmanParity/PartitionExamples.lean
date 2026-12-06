module

public import NewmanParity.PartitionCount
import NewmanParity.PartitionParityCertificate
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-! First parity occurrences in four quadratic progressions, by partition counting. -/

public section

namespace NewmanParity

private theorem admissible_lt_seven {m : ℕ} (hm : Admissible m) (h : m < 7) :
    m = 1 ∨ m = 5 := by
  have hp := hm.pos
  interval_cases m <;> first | decide | exact False.elim ((by decide : ¬ Admissible _) hm)

private theorem least_parity_one {D residue : ℕ} (h : 1 ∈ ParityMultipliers D residue) :
    IsLeast (ParityMultipliers D residue) 1 :=
  ⟨h, fun _ hm => (mem_parityMultipliers.mp hm).1.pos⟩

/-- The least odd multiplier for `D = 23`. -/
theorem firstOdd_23 : IsLeast (ParityMultipliers 23 1) 1 := by
  apply least_parity_one
  rw [mem_parityMultipliers]
  exact ⟨by decide, by norm_num [progressionIndex_def]⟩

/-- The least even multiplier for `D = 23`. -/
theorem firstEven_23 : IsLeast (ParityMultipliers 23 0) 7 := by
  constructor
  · rw [mem_parityMultipliers]
    exact ⟨by decide, by norm_num [progressionIndex_def, partitionNumber_fortySeven]⟩
  · intro m hm
    by_contra! h
    obtain ⟨ha, hp⟩ := mem_parityMultipliers.mp hm
    rcases admissible_lt_seven ha h with rfl | rfl <;>
      norm_num [progressionIndex_def, partitionNumber_twentyFour] at hp

/-- The least odd multiplier for `D = 47`. -/
theorem firstOdd_47 : IsLeast (ParityMultipliers 47 1) 5 := by
  constructor
  · rw [mem_parityMultipliers]
    exact ⟨by decide, by norm_num [progressionIndex_def, partitionNumber_fortyNine]⟩
  · intro m hm
    by_contra! h
    obtain ⟨ha, hp⟩ := mem_parityMultipliers.mp hm
    rcases admissible_lt_seven ha (by omega) with rfl | rfl
    · norm_num [progressionIndex_def, partitionNumber_two] at hp
    · omega

/-- The least even multiplier for `D = 47`. -/
theorem firstEven_47 : IsLeast (ParityMultipliers 47 0) 1 := by
  apply least_parity_one
  rw [mem_parityMultipliers]
  exact ⟨by decide, by norm_num [progressionIndex_def, partitionNumber_two]⟩

/-- The least odd multiplier for `D = 71`. -/
theorem firstOdd_71 : IsLeast (ParityMultipliers 71 1) 1 := by
  apply least_parity_one
  rw [mem_parityMultipliers]
  exact ⟨by decide, by norm_num [progressionIndex_def, partitionNumber_three]⟩

/-- The least even multiplier for `D = 71`. -/
theorem firstEven_71 : IsLeast (ParityMultipliers 71 0) 5 := by
  constructor
  · rw [mem_parityMultipliers]
    exact ⟨by decide, by norm_num [progressionIndex_def, partitionNumber_seventyFour]⟩
  · intro m hm
    by_contra! h
    obtain ⟨ha, hp⟩ := mem_parityMultipliers.mp hm
    rcases admissible_lt_seven ha (by omega) with rfl | rfl
    · norm_num [progressionIndex_def, partitionNumber_three] at hp
    · omega

/-- The least odd multiplier for `D = 95`. -/
theorem firstOdd_95 : IsLeast (ParityMultipliers 95 1) 1 := by
  apply least_parity_one
  rw [mem_parityMultipliers]
  exact ⟨by decide, by simpa [progressionIndex_def] using partitionParities_95.1⟩

private theorem admissible_lt_thirteen {m : ℕ} (hm : Admissible m) (h : m < 13) :
    m = 1 ∨ m = 5 ∨ m = 7 ∨ m = 11 := by
  have hp := hm.pos
  interval_cases m <;> first | decide | exact False.elim ((by decide : ¬ Admissible _) hm)

/-- The least even multiplier for `D = 95`. -/
theorem firstEven_95 : IsLeast (ParityMultipliers 95 0) 13 := by
  constructor
  · rw [mem_parityMultipliers]
    exact ⟨by decide, by simpa [progressionIndex_def] using partitionParities_95.2.2.2.2⟩
  · intro m hm
    by_contra! h
    obtain ⟨ha, hp⟩ := mem_parityMultipliers.mp hm
    rcases admissible_lt_thirteen ha h with rfl | rfl | rfl | rfl
    · have hodd := partitionParities_95.1
      norm_num [progressionIndex_def] at hp
      omega
    · have hodd := partitionParities_95.2.1
      norm_num [progressionIndex_def] at hp
      omega
    · have hodd := partitionParities_95.2.2.1
      norm_num [progressionIndex_def] at hp
      omega
    · have hodd := partitionParities_95.2.2.2.1
      norm_num [progressionIndex_def] at hp
      omega

end NewmanParity
