module

public import NewmanParity.PartitionSeries
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

/-! Finite Euler-recurrence certificates for the partition parities in the examples. -/

public section

namespace NewmanParity

open PowerSeries

private def signedOffsets (B : ℕ) : List ℤ :=
  (List.range B).flatMap fun (i : ℕ) => [(i : ℤ) + 1, -((i : ℤ) + 1)]

private theorem mem_signedOffsets {B : ℕ} {i : ℤ} :
    i ∈ signedOffsets B ↔ i ≠ 0 ∧ -(B : ℤ) ≤ i ∧ i ≤ B := by
  simp only [signedOffsets, List.mem_flatMap, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false]
  constructor
  · rintro ⟨k, hk, rfl | rfl⟩ <;> omega
  · rintro ⟨hi, hlo, hhi⟩
    by_cases h : 0 < i
    · exact ⟨(i - 1).toNat, by omega, Or.inl (by omega)⟩
    · exact ⟨(-i - 1).toNat, by omega, Or.inr (by omega)⟩

private theorem nodup_signedOffsets (B : ℕ) : (signedOffsets B).Nodup := by
  induction B with
  | zero => simp [signedOffsets]
  | succ B ih =>
    have he : signedOffsets (B + 1) = signedOffsets B ++ [(B : ℤ) + 1, -((B : ℤ) + 1)] := by
      simp [signedOffsets, List.range_succ]
    rw [he]
    rw [List.nodup_append]
    refine ⟨ih, by simp; omega, ?_⟩
    intro i hi j hj e
    subst j
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    have hi' := mem_signedOffsets.mp hi
    rcases hj with rfl | rfl <;> omega

private theorem signed_index_le_of_pentagonal_le {K n : ℕ} {i : ℤ}
    (hneg : n < pentagonal (-((K : ℤ) + 1))) (hpos : n < pentagonal ((K : ℤ) + 1))
    (hi : pentagonal i ≤ n) : -(K : ℤ) ≤ i ∧ i ≤ K := by
  constructor
  · by_contra! h
    have he : pentagonal (-((K : ℤ) + 1)) ≤ pentagonal i :=
      pentagonal_strictAntiOn.antitoneOn (by simp; omega) (by simp) (by omega)
    omega
  · by_contra! h
    have he : pentagonal ((K : ℤ) + 1) ≤ pentagonal i :=
      pentagonal_strictMonoOn.monotoneOn (by simp; omega) (by simp; omega) (by omega)
    omega

private theorem coeff_pentagonalSeries_zmod_two (i : ℤ) :
    (pentagonalSeries (ZMod 2)).coeff (pentagonal i) = 1 := by
  rw [coeff_pentagonalSeries_pentagonal, Int.coe_negOnePow]
  have he : (-1 : ZMod 2) = 1 := by decide +kernel
  rw [he, one_pow]

private noncomputable def boundedEuler (B : ℕ) : PowerSeries (ZMod 2) :=
  1 + ((signedOffsets B).map fun i => X ^ pentagonal i).sum

private theorem signedOffsets_sum_ite (l : List ℤ) {i : ℤ} (hl : l.Nodup) :
    (l.map fun j => if i = j then (1 : ZMod 2) else 0).sum = if i ∈ l then 1 else 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨han, hl⟩ := List.nodup_cons.mp hl
    by_cases h : i = a
    · subst i; simp [han, ih hl]
    · simp [h, ih hl]

private theorem coeff_boundedEuler (K n : ℕ)
    (hneg : n < pentagonal (-((K : ℤ) + 1))) (hpos : n < pentagonal ((K : ℤ) + 1)) :
    (boundedEuler K).coeff n = (pentagonalSeries (ZMod 2)).coeff n := by
  have hzero : pentagonal 0 = 0 := by norm_num [pentagonal_def]
  simp only [boundedEuler, map_add, map_list_sum, List.map_map, coeff_one]
  change (if n = 0 then 1 else 0) +
    ((signedOffsets K).map fun i => coeff n (X ^ pentagonal i : PowerSeries (ZMod 2))).sum = _
  simp only [coeff_X_pow]
  by_cases h : n ∈ Set.range pentagonal
  · obtain ⟨i, rfl⟩ := h
    rw [coeff_pentagonalSeries_zmod_two]
    simp only [pentagonal_inj, signedOffsets_sum_ite _ (nodup_signedOffsets K)]
    by_cases hi : i = 0
    · subst i; simp [hzero, mem_signedOffsets]
    · have hz : pentagonal i ≠ 0 := fun e => hi (pentagonal_injective (e.trans hzero.symm))
      have hm := mem_signedOffsets.mpr ⟨hi, signed_index_le_of_pentagonal_le hneg hpos le_rfl⟩
      simp [hz, hm]
  · rw [coeff_pentagonalSeries_eq_zero _ h,
      ite_eq_right (fun e => h ⟨0, hzero.trans e.symm⟩), zero_add]
    apply List.sum_eq_zero
    intro a ha
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp ha
    exact ite_eq_right (fun e => h ⟨j, e.symm⟩)

private theorem coeff_sum_mul_partitionSeries (l : List ℤ) (n : ℕ) :
    coeff n ((l.map fun i => X ^ pentagonal i).sum * partitionSeries (ZMod 2)) =
      (l.map fun i =>
        if pentagonal i ≤ n then (partitionNumber (n - pentagonal i) : ZMod 2) else 0).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, add_mul, map_add, coeff_X_pow_mul',
      coeff_partitionSeries, ih]

private theorem partitionParity_euler {K n : ℕ}
    (hneg : n < pentagonal (-((K : ℤ) + 1))) (hpos : n < pentagonal ((K : ℤ) + 1))
    (hp : 0 < n) :
    (partitionNumber n : ZMod 2) = ((signedOffsets K).map fun i =>
      if pentagonal i ≤ n then (partitionNumber (n - pentagonal i) : ZMod 2) else 0).sum := by
  let P := partitionSeries (ZMod 2)
  have he : coeff n (boundedEuler K * P) = 0 := by
    have hz : coeff n (pentagonalSeries (ZMod 2) * P) = 0 := by
      rw [show pentagonalSeries (ZMod 2) * P = 1 from
        pentagonalSeries_mul_partitionSeries _, coeff_one, ite_eq_right hp.ne']
    rw [← hz, coeff_mul, coeff_mul]
    apply Finset.sum_congr rfl
    intro a ha
    have he := Finset.mem_antidiagonal.mp ha
    rw [coeff_boundedEuler K a.1 (by omega) (by omega)]
  dsimp only [P] at he
  simp only [boundedEuler, add_mul, one_mul, map_add, coeff_sum_mul_partitionSeries,
    coeff_partitionSeries] at he
  exact (eq_neg_of_add_eq_zero_left he).trans (CharTwo.neg_eq _)

private def pentagonalIndex (i : ℤ) : ℕ := (i * (3 * i - 1) / 2).toNat

private theorem pentagonalIndex_eq (i : ℤ) : pentagonalIndex i = pentagonal i :=
  (pentagonal_def i).symm

private def bitDigit (b i : ℕ) : ℕ := b / 2 ^ i % 2

private theorem bitDigit_push_zero (b r : ℕ) (hr : r < 2) :
    bitDigit (2 * b + r) 0 = r := by
  simp only [bitDigit, pow_zero, Nat.div_one]
  omega

private theorem bitDigit_push_succ (b r i : ℕ) (hr : r < 2) :
    bitDigit (2 * b + r) (i + 1) = bitDigit b i := by
  have h : (2 * b + r) / 2 = b := by omega
  simp only [bitDigit, pow_succ', ← Nat.div_div_eq_div_mul, h]

private def nextParityDigit (K n b : ℕ) : ℕ :=
  (((signedOffsets K).map fun i =>
    if pentagonalIndex i ≤ n then bitDigit b (pentagonalIndex i - 1) else 0).sum) % 2

private def parityCode (K : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 =>
    let b := parityCode K n
    2 * b + nextParityDigit K (n + 1) b

private theorem pentagonal_ne_zero_of_mem {K : ℕ} {i : ℤ} (hi : i ∈ signedOffsets K) :
    0 < pentagonal i := by
  apply Nat.pos_of_ne_zero
  intro h
  exact (mem_signedOffsets.mp hi).1 (pentagonal_injective (h.trans (by norm_num [pentagonal_def])))

private theorem nextParityDigit_eq {K n b : ℕ}
    (hneg : n + 1 < pentagonal (-((K : ℤ) + 1)))
    (hpos : n + 1 < pentagonal ((K : ℤ) + 1))
    (h : ∀ j ≤ n, bitDigit b (n - j) = partitionNumber j % 2) :
    nextParityDigit K (n + 1) b = partitionNumber (n + 1) % 2 := by
  let f (i : ℤ) : ℕ :=
    if pentagonal i ≤ n + 1 then bitDigit b (pentagonal i - 1) else 0
  let g (i : ℤ) : ZMod 2 :=
    if pentagonal i ≤ n + 1 then (partitionNumber (n + 1 - pentagonal i) : ZMod 2) else 0
  have hfg : ((signedOffsets K).map fun i => (f i : ZMod 2)) = (signedOffsets K).map g := by
    apply List.map_congr_left
    intro i hi
    by_cases hle : pentagonal i ≤ n + 1
    · have hp := pentagonal_ne_zero_of_mem hi
      have he : n - (n + 1 - pentagonal i) = pentagonal i - 1 := by omega
      rw [show f i = bitDigit b (pentagonal i - 1) by simp [f, hle],
        show g i = (partitionNumber (n + 1 - pentagonal i) : ZMod 2) by simp [g, hle],
        ← he, h (n + 1 - pentagonal i) (by omega), ZMod.natCast_mod]
    · simp [f, g, hle]
  have hs (l : List ℤ) : ((l.map f).sum : ZMod 2) = (l.map fun i => (f i : ZMod 2)).sum := by
    induction l with
    | nil => simp
    | cons a l ih => simp [ih]
  have he : ((partitionNumber (n + 1) : ℕ) : ZMod 2) = ((signedOffsets K).map f).sum := by
    rw [hs, hfg]
    exact partitionParity_euler hneg hpos (Nat.succ_pos _)
  simpa only [ZMod.val_natCast, nextParityDigit, pentagonalIndex_eq, f] using
    (congrArg ZMod.val he).symm

private theorem bitDigit_parityCode (K n : ℕ)
    (hneg : n < pentagonal (-((K : ℤ) + 1))) (hpos : n < pentagonal ((K : ℤ) + 1))
    (j : ℕ) (hj : j ≤ n) :
    bitDigit (parityCode K n) (n - j) = partitionNumber j % 2 := by
  induction n generalizing j with
  | zero =>
    have h : j = 0 := by omega
    subst j
    simp [parityCode, bitDigit]
  | succ n ih =>
    have hr : nextParityDigit K (n + 1) (parityCode K n) < 2 := Nat.mod_lt _ (by decide)
    rw [parityCode]
    by_cases h : j = n + 1
    · subst j
      rw [Nat.sub_self, bitDigit_push_zero _ _ hr]
      exact nextParityDigit_eq hneg hpos (ih (by omega) (by omega))
    · have he : n + 1 - j = n - j + 1 := by omega
      rw [he, bitDigit_push_succ _ _ _ hr]
      exact ih (by omega) (by omega) j (by omega)

/-- All parities through index 35, packed as the base-two digits of the Euler recurrence. -/
theorem partitionParities_through35 (n : ℕ) (hn : n ≤ 35) :
    partitionNumber n % 2 = 59876743245 / 2 ^ (35 - n) % 2 := by
  have hcode : parityCode 5 35 = 59876743245 := by decide +kernel
  have h := bitDigit_parityCode 5 35 (by norm_num [pentagonal_def])
    (by norm_num [pentagonal_def]) n hn
  rwa [hcode, bitDigit, eq_comm] at h

set_option maxHeartbeats 2000000 in
-- The kernel reduces the packed recurrence up to index 669.
private theorem parityCode_669_bits :
    let b := parityCode 21 669
    bitDigit b (669 - 4) = 1 ∧ bitDigit b (669 - 99) = 1 ∧ bitDigit b (669 - 194) = 1 ∧
    bitDigit b (669 - 479) = 1 ∧ bitDigit b 0 = 0 := by
  decide +kernel

/-- Parities at the first five admissible multipliers of the `D = 95` progression. -/
theorem partitionParities_95 :
    partitionNumber 4 % 2 = 1 ∧ partitionNumber 99 % 2 = 1 ∧ partitionNumber 194 % 2 = 1 ∧
    partitionNumber 479 % 2 = 1 ∧ partitionNumber 669 % 2 = 0 := by
  have h (j : ℕ) (hj : j ≤ 669) := bitDigit_parityCode 21 669 (by norm_num [pentagonal_def])
    (by norm_num [pentagonal_def]) j hj
  exact ⟨(h 4 (by decide)).symm.trans parityCode_669_bits.1,
    (h 99 (by decide)).symm.trans parityCode_669_bits.2.1,
    (h 194 (by decide)).symm.trans parityCode_669_bits.2.2.1,
    (h 479 (by decide)).symm.trans parityCode_669_bits.2.2.2.1,
    (h 669 le_rfl).symm.trans parityCode_669_bits.2.2.2.2⟩

set_option maxHeartbeats 8000000 in
-- Reduce the finite packed Euler recurrence and extract the required bits.
private theorem parityCode_174_bits :
    let b := parityCode 10 174
    bitDigit b (174 - 7) = 1 ∧
      bitDigit b (174 - 174) = 0 := by
  decide +kernel

/-- Partition parities at the admissible multipliers up to the last one needed for `D = 167`. -/
theorem partitionParities_167 :
    partitionNumber 7 % 2 = 1 ∧
      partitionNumber 174 % 2 = 0 := by
  have h (j : ℕ) (hj : j ≤ 174) := bitDigit_parityCode 10 174 (by norm_num [pentagonal_def])
    (by norm_num [pentagonal_def]) j hj
  obtain ⟨b7, b174⟩ := parityCode_174_bits
  exact ⟨(h 7 (by decide)).symm.trans b7,
    (h 174 (by decide)).symm.trans b174⟩

set_option maxHeartbeats 8000000 in
-- Reduce the finite packed Euler recurrence and extract the required bits.
private theorem parityCode_1568_bits :
    let b := parityCode 32 1568
    bitDigit b (1568 - 13) = 1 ∧
      bitDigit b (1568 - 324) = 1 ∧
      bitDigit b (1568 - 635) = 1 ∧
      bitDigit b (1568 - 1568) = 0 := by
  decide +kernel

/-- Partition parities at the admissible multipliers up to the last one needed for `D = 311`. -/
theorem partitionParities_311 :
    partitionNumber 13 % 2 = 1 ∧
      partitionNumber 324 % 2 = 1 ∧
      partitionNumber 635 % 2 = 1 ∧
      partitionNumber 1568 % 2 = 0 := by
  have h (j : ℕ) (hj : j ≤ 1568) := bitDigit_parityCode 32 1568 (by norm_num [pentagonal_def])
    (by norm_num [pentagonal_def]) j hj
  obtain ⟨b13, b324, b635, b1568⟩ := parityCode_1568_bits
  exact ⟨(h 13 (by decide)).symm.trans b13,
    (h 324 (by decide)).symm.trans b324,
    (h 635 (by decide)).symm.trans b635,
    (h 1568 (by decide)).symm.trans b1568⟩

set_option maxHeartbeats 8000000 in
-- Reduce the finite packed Euler recurrence and extract the required bits.
private theorem parityCode_2528_bits :
    let b := parityCode 41 2528
    bitDigit b (2528 - 15) = 0 ∧
      bitDigit b (2528 - 374) = 0 ∧
      bitDigit b (2528 - 733) = 0 ∧
      bitDigit b (2528 - 1810) = 0 ∧
      bitDigit b (2528 - 2528) = 1 := by
  decide +kernel

/-- Partition parities at the admissible multipliers up to the last one needed for `D = 359`. -/
theorem partitionParities_359 :
    partitionNumber 15 % 2 = 0 ∧
      partitionNumber 374 % 2 = 0 ∧
      partitionNumber 733 % 2 = 0 ∧
      partitionNumber 1810 % 2 = 0 ∧
      partitionNumber 2528 % 2 = 1 := by
  have h (j : ℕ) (hj : j ≤ 2528) := bitDigit_parityCode 41 2528 (by norm_num [pentagonal_def])
    (by norm_num [pentagonal_def]) j hj
  obtain ⟨b15, b374, b733, b1810, b2528⟩ := parityCode_2528_bits
  exact ⟨(h 15 (by decide)).symm.trans b15,
    (h 374 (by decide)).symm.trans b374,
    (h 733 (by decide)).symm.trans b733,
    (h 1810 (by decide)).symm.trans b1810,
    (h 2528 (by decide)).symm.trans b2528⟩

end NewmanParity
