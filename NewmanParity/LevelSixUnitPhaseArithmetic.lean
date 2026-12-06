module

public import NewmanParity.LevelSixUnitTraceCounts
import all NewmanParity.LevelSixUnitTraceCounts
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Divisor sums for the unit-trace cusp phases

After the width `w` is removed from the first factor, the restriction on the two
factors is symmetric. Inclusion–exclusion at two and three then evaluates the
weighted counts in terms of the ordinary divisor sum.
-/

public section

open scoped BigOperators

namespace NewmanParity

/-- The sum-of-divisors function at `m / b`, supported only on multiples of `b`. -/
def levelSixDivisorSumAt (b m : ℕ) : ℤ :=
  if b ∣ m then (ArithmeticFunction.sigma 1 (m / b) : ℤ) else 0

local notation "S" => levelSixDivisorSumAt
local notation "σ₁" => ArithmeticFunction.sigma 1

private theorem divisorSumAt_one (m : ℕ) : S 1 m = (σ₁ m : ℤ) := by
  simp [levelSixDivisorSumAt]

private theorem divisorSumAt_mul_cancel {c : ℕ} (hc : 0 < c) (b m : ℕ) :
    S (c * b) (c * m) = S b m := by
  simp only [levelSixDivisorSumAt, Nat.mul_dvd_mul_iff_left hc, Nat.mul_div_mul_left _ _ hc]

private theorem divisorSumAt_comp {b m : ℕ} (hb : b ∣ m) (a : ℕ) :
    S a (m / b) = S (b * a) m := by
  simp only [levelSixDivisorSumAt, Nat.dvd_div_iff_mul_dvd hb, Nat.div_div_eq_div_mul]

private def scaleFactorPair {u v : ℕ} (hu : u ≠ 0) (hv : v ≠ 0) :
    (ℕ × ℕ) ↪ (ℕ × ℕ) where
  toFun x := (u * x.1, v * x.2)
  inj' := by
    intro x y h
    exact Prod.ext ((Nat.mul_right_inj hu).mp (congrArg Prod.fst h))
      ((Nat.mul_right_inj hv).mp (congrArg Prod.snd h))

private theorem map_scaleFactorPair {n u v : ℕ} (hn : n ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    (h : u * v ∣ n) :
    (n / (u * v)).divisorsAntidiagonal.map (scaleFactorPair hu hv) =
      n.divisorsAntidiagonal.filter (fun x ↦ u ∣ x.1 ∧ v ∣ x.2) := by
  have huv := mul_ne_zero hu hv
  have hn' : n / (u * v) ≠ 0 := by
    intro hz
    apply hn
    rw [← Nat.div_mul_cancel h, hz, zero_mul]
  ext x
  constructor
  · intro hx
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_map.mp hx
    have hab' := (Nat.mem_divisorsAntidiagonal.mp hab).1
    change a * b = n / (u * v) at hab'
    refine Finset.mem_filter.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨?_, hn⟩,
      dvd_mul_right u a, dvd_mul_right v b⟩
    change (u * a) * (v * b) = n
    rw [show (u * a) * (v * b) = (a * b) * (u * v) by ring, hab', Nat.div_mul_cancel h]
  · intro hx
    obtain ⟨hx, ⟨a, ha⟩, ⟨b, hb⟩⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_map.mpr ⟨(a, b), Nat.mem_divisorsAntidiagonal.mpr ⟨?_, hn'⟩,
      Prod.ext ha.symm hb.symm⟩
    change a * b = n / (u * v)
    apply (Nat.mul_left_inj huv).mp
    rw [Nat.div_mul_cancel h, show a * b * (u * v) = (u * a) * (v * b) by ring,
      ← ha, ← hb, (Nat.mem_divisorsAntidiagonal.mp hx).1]

private theorem sum_antidiagonal_snd (n : ℕ) :
    ∑ x ∈ n.divisorsAntidiagonal, (x.2 : ℤ) = (σ₁ n : ℤ) := by
  rw [Nat.sum_divisorsAntidiagonal' (fun _ b ↦ (b : ℤ)), ArithmeticFunction.sigma_one_apply]
  push_cast
  rfl

private theorem sum_scaled_snd {n u v : ℕ} (hn : n ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) :
    ∑ x ∈ n.divisorsAntidiagonal.filter (fun x ↦ u ∣ x.1 ∧ v ∣ x.2), (x.2 : ℤ) =
      (v : ℤ) * S (u * v) n := by
  by_cases h : u * v ∣ n
  · rw [← map_scaleFactorPair hn hu hv h, Finset.sum_map, levelSixDivisorSumAt, ite_eq_left h]
    change (∑ x ∈ (n / (u * v)).divisorsAntidiagonal, ((v * x.2 : ℕ) : ℤ)) = _
    simp only [Nat.cast_mul, ← Finset.mul_sum, sum_antidiagonal_snd]
  · rw [levelSixDivisorSumAt, ite_eq_right h, mul_zero]
    apply Finset.sum_eq_zero
    intro x hx
    obtain ⟨hx, ha, hb⟩ := Finset.mem_filter.mp hx
    exact (h ((Nat.mem_divisorsAntidiagonal.mp hx).1 ▸ Nat.mul_dvd_mul ha hb)).elim

private theorem sum_left_dvd {n p : ℕ} (hn : n ≠ 0) (hp : p ≠ 0) :
    ∑ x ∈ n.divisorsAntidiagonal.filter (fun x ↦ p ∣ x.1), (x.2 : ℤ) = S p n := by
  simpa using sum_scaled_snd hn hp (one_ne_zero : (1 : ℕ) ≠ 0)

private theorem sum_right_dvd {n p : ℕ} (hn : n ≠ 0) (hp : p ≠ 0) :
    ∑ x ∈ n.divisorsAntidiagonal.filter (fun x ↦ p ∣ x.2), (x.2 : ℤ) = (p : ℤ) * S p n := by
  simpa using sum_scaled_snd hn (one_ne_zero : (1 : ℕ) ≠ 0) hp

private theorem sigma_mul_prime {p m : ℕ} (hp : p.Prime) (hm : m ≠ 0) :
    (σ₁ (p * m) : ℤ) = ((p : ℤ) + 1) * (σ₁ m : ℤ) - (p : ℤ) * S p m := by
  have hn := mul_ne_zero hp.ne_zero hm
  have hsum : (σ₁ (p * m) : ℤ) + (p : ℤ) * S (p * p) (p * m) =
      S p (p * m) + (p : ℤ) * S p (p * m) := calc
    _ = (∑ x ∈ (p * m).divisorsAntidiagonal, (x.2 : ℤ)) +
        ∑ x ∈ (p * m).divisorsAntidiagonal.filter (fun x ↦ p ∣ x.1 ∧ p ∣ x.2), (x.2 : ℤ) := by
          rw [sum_antidiagonal_snd, sum_scaled_snd hn hp.ne_zero hp.ne_zero]
    _ = (∑ x ∈ (p * m).divisorsAntidiagonal.filter (fun x ↦ p ∣ x.1), (x.2 : ℤ)) +
        ∑ x ∈ (p * m).divisorsAntidiagonal.filter (fun x ↦ p ∣ x.2), (x.2 : ℤ) := by
          simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro x hx
          have h : p ∣ x.1 ∨ p ∣ x.2 := hp.dvd_mul.mp
            ((Nat.mem_divisorsAntidiagonal.mp hx).1.symm ▸ dvd_mul_right p m)
          rcases h with h | h
          · by_cases hh : p ∣ x.2 <;> simp [h, hh]
          · by_cases hh : p ∣ x.1 <;> simp [h, hh]
    _ = _ := by rw [sum_left_dvd hn hp.ne_zero, sum_right_dvd hn hp.ne_zero]
  have hs : S p (p * m) = (σ₁ m : ℤ) := by
    simpa only [Nat.mul_one, divisorSumAt_one] using divisorSumAt_mul_cancel hp.pos 1 m
  rw [divisorSumAt_mul_cancel hp.pos, hs] at hsum
  linear_combination hsum

private theorem divisorSumAt_mul_prime {b p m : ℕ} (hp : p.Prime) (hm : m ≠ 0)
    (hc : b.Coprime p) : S b (p * m) = ((p : ℤ) + 1) * S b m - (p : ℤ) * S (b * p) m := by
  have hd : b ∣ p * m ↔ b ∣ m := ⟨hc.dvd_of_dvd_mul_left, fun h ↦ dvd_mul_of_dvd_right h _⟩
  by_cases hb : b ∣ m
  · have hmb : m / b ≠ 0 := by
      intro h
      exact hm (by rw [← Nat.div_mul_cancel hb, h, zero_mul])
    have hs := sigma_mul_prime hp hmb
    rw [divisorSumAt_comp hb] at hs
    have hh : S b (p * m) = (σ₁ (p * (m / b)) : ℤ) := by
      simp only [levelSixDivisorSumAt, hd, ite_eq_left hb, Nat.mul_div_assoc p hb]
    rw [hh, show S b m = (σ₁ (m / b) : ℤ) by simp only [levelSixDivisorSumAt, ite_eq_left hb]]
    exact hs
  · have hbp : ¬ b * p ∣ m := fun h ↦ hb ((dvd_mul_right b p).trans h)
    simp [levelSixDivisorSumAt, hd, hb, hbp]

private abbrev commonPrime (p : ℕ) (x : ℕ × ℕ) : Prop := p ∣ x.1 ∧ p ∣ x.2

private abbrev phaseAllowed (w : ℕ) (x : ℕ × ℕ) : Prop :=
  (commonPrime 2 x → 2 ∣ w) ∧ (commonPrime 3 x → 3 ∣ w)

private theorem commonPrime_six (x : ℕ × ℕ) :
    commonPrime 6 x ↔ commonPrime 2 x ∧ commonPrime 3 x := by
  constructor
  · intro h
    refine ⟨⟨(by decide : 2 ∣ 6).trans h.1, (by decide : 2 ∣ 6).trans h.2⟩,
      ⟨(by decide : 3 ∣ 6).trans h.1, (by decide : 3 ∣ 6).trans h.2⟩⟩
  · rintro ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩
    exact ⟨(by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd h₁ h₃,
      (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd h₂ h₄⟩

private theorem gcd_dvd_iff_phaseAllowed (w : ℕ) (x : ℕ × ℕ) :
    Nat.gcd (Nat.gcd x.1 x.2) 6 ∣ w ↔ phaseAllowed w x := by
  let g := Nat.gcd (Nat.gcd x.1 x.2) 6
  have hg : g ∣ 6 := Nat.gcd_dvd_right _ _
  have h₂ : 2 ∣ g ↔ commonPrime 2 x := by simp [g, Nat.dvd_gcd_iff]
  have h₃ : 3 ∣ g ↔ commonPrime 3 x := by simp [g, Nat.dvd_gcd_iff]
  change g ∣ w ↔ (commonPrime 2 x → 2 ∣ w) ∧ (commonPrime 3 x → 3 ∣ w)
  rw [← h₂, ← h₃]
  constructor
  · exact fun h ↦ ⟨fun h₂ ↦ h₂.trans h, fun h₃ ↦ h₃.trans h⟩
  · clear h₂ h₃
    rintro ⟨hd₂, hd₃⟩
    have hg' : g ≤ 6 := Nat.le_of_dvd (by decide) hg
    interval_cases g <;> norm_num at *
    · exact hd₂
    · exact hd₃
    · exact (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd hd₂ hd₃

private theorem phaseAllowed_scale (w : ℕ) (x : ℕ × ℕ) :
    phaseAllowed w (w * x.1, x.2) ↔ phaseAllowed w x := by
  simp only [phaseAllowed, commonPrime, Nat.Prime.dvd_mul (by decide : Nat.Prime 2),
    Nat.Prime.dvd_mul (by decide : Nat.Prime 3)]
  by_cases h₂ : 2 ∣ w <;> by_cases h₃ : 3 ∣ w <;> simp [h₂, h₃]

private theorem mem_blockPairs {n w : ℕ} (hn : n ≠ 0) (x : ℕ × ℕ) :
    x ∈ levelSixUnitBlockPairs n w ↔
      x ∈ n.divisorsAntidiagonal.filter (fun x ↦ w ∣ x.1 ∧ phaseAllowed w x) := by
  rw [levelSixUnitBlockPairs, Finset.mem_filter, Finset.mem_filter, Nat.mem_divisorsAntidiagonal,
    gcd_dvd_iff_phaseAllowed]
  constructor
  · exact fun h ↦ ⟨⟨h.2.1, hn⟩, h.2.2⟩
  · intro h
    have hx₁ : x.1 ∣ n := ⟨x.2, h.1.1.symm⟩
    have hx₂ : x.2 ∣ n := ⟨x.1, h.1.1.symm.trans (Nat.mul_comm _ _)⟩
    refine ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_range.mpr ?_⟩, h.1.1, h.2⟩
    · exact Nat.lt_succ_of_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hx₁)
    · exact Nat.lt_succ_of_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hx₂)

private theorem blockPairs_map {n w : ℕ} (hn : n ≠ 0) (hw : w ≠ 0) (h : w ∣ n) :
    levelSixUnitBlockPairs n w =
      ((n / w).divisorsAntidiagonal.filter (phaseAllowed w)).map
        (scaleFactorPair hw (one_ne_zero : (1 : ℕ) ≠ 0)) := by
  ext x
  rw [mem_blockPairs hn]
  have he := map_scaleFactorPair hn hw (one_ne_zero : (1 : ℕ) ≠ 0)
    (show w * 1 ∣ n by simpa using h)
  simp only [Nat.mul_one, one_dvd, and_true] at he
  have he' : ∀ y : ℕ × ℕ,
      phaseAllowed w (scaleFactorPair hw (one_ne_zero : (1 : ℕ) ≠ 0) y) ↔ phaseAllowed w y := by
    intro y
    simpa only [scaleFactorPair, Function.Embedding.coeFn_mk, one_mul] using phaseAllowed_scale w y
  have hf : ((n / w).divisorsAntidiagonal.filter (phaseAllowed w)).map
      (scaleFactorPair hw (one_ne_zero : (1 : ℕ) ≠ 0)) =
      (((n / w).divisorsAntidiagonal).map
        (scaleFactorPair hw (one_ne_zero : (1 : ℕ) ≠ 0))).filter (phaseAllowed w) := by
    rw [Finset.filter_map]
    congr 1
    ext y
    simp only [Finset.mem_filter, Function.comp_apply, he']
  rw [hf, he]
  simp [and_assoc]

/-- Swapping the two factors after removing the cusp width preserves the blocks.
In particular the two cusp exponents have the same sum. -/
theorem levelSixUnitBlockPairs_sum_div_width {n w : ℕ} (hn : n ≠ 0) (hw : 0 < w) (h : w ∣ n) :
    (∑ ad ∈ levelSixUnitBlockPairs n w, ad.1 / w) = ∑ ad ∈ levelSixUnitBlockPairs n w, ad.2 := by
  rw [blockPairs_map hn hw.ne' h, Finset.sum_map, Finset.sum_map]
  change (∑ x ∈ (n / w).divisorsAntidiagonal.filter (phaseAllowed w), (w * x.1) / w) =
    ∑ x ∈ (n / w).divisorsAntidiagonal.filter (phaseAllowed w), 1 * x.2
  simp only [Nat.mul_div_cancel_left _ hw, one_mul]
  have swap_mem (x : ℕ × ℕ)
      (hx : x ∈ (n / w).divisorsAntidiagonal.filter (phaseAllowed w)) :
      x.swap ∈ (n / w).divisorsAntidiagonal.filter (phaseAllowed w) := by
    obtain ⟨hm, h₂, h₃⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨Nat.swap_mem_divisorsAntidiagonal.mpr hm,
      fun h ↦ h₂ h.symm, fun h ↦ h₃ h.symm⟩
  exact Finset.sum_bij' (fun x _ ↦ x.swap) (fun x _ ↦ x.swap) swap_mem swap_mem
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

private theorem phaseCount_eq_sum {n w : ℕ} (hn : n ≠ 0) (hw : w ≠ 0) (h : w ∣ n) :
    (levelSixUnitPhaseCount n w : ℤ) = (Nat.totient w : ℤ) *
      ∑ x ∈ (n / w).divisorsAntidiagonal.filter (phaseAllowed w), (x.2 : ℤ) := by
  rw [levelSixUnitPhaseCount, blockPairs_map hn hw h, Finset.sum_map]
  change ((Nat.totient w * ∑ x ∈ (n / w).divisorsAntidiagonal.filter (phaseAllowed w),
    1 * x.2 : ℕ) : ℤ) = _
  simp only [one_mul, Nat.cast_mul, Nat.cast_sum]

private theorem sum_allowed {n : ℕ} (hn : n ≠ 0) (w : ℕ) :
    ∑ x ∈ n.divisorsAntidiagonal.filter (phaseAllowed w), (x.2 : ℤ) =
      (σ₁ n : ℤ) - (if 2 ∣ w then 0 else 2 * S 4 n) -
        (if 3 ∣ w then 0 else 3 * S 9 n) + (if 2 ∣ w ∨ 3 ∣ w then 0 else 6 * S 36 n) := by
  have h₂ := sum_scaled_snd hn (by decide : 2 ≠ 0) (by decide : 2 ≠ 0)
  have h₃ := sum_scaled_snd hn (by decide : 3 ≠ 0) (by decide : 3 ≠ 0)
  have h₆ := sum_scaled_snd hn (by decide : 6 ≠ 0) (by decide : 6 ≠ 0)
  norm_num at h₂ h₃ h₆
  rw [← sum_antidiagonal_snd, ← h₂, ← h₃, ← h₆]
  by_cases hw₂ : 2 ∣ w <;> by_cases hw₃ : 3 ∣ w <;>
    simp only [hw₂, hw₃, ite_true, ite_false, false_or, true_or, or_true, sub_zero, add_zero,
      Finset.sum_filter, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib] <;>
    apply Finset.sum_congr rfl <;> intro x hx <;>
    have hx₆ := commonPrime_six x <;>
    by_cases hx₂ : commonPrime 2 x <;> by_cases hx₃ : commonPrime 3 x <;>
    simp only [phaseAllowed, commonPrime] at hx₂ hx₃ hx₆ ⊢ <;>
    simp [hw₂, hw₃, hx₂, hx₃, hx₆]

private theorem six_mul_div_width (m : ℕ) {w : ℕ} (hw : w ∣ 6) :
    (6 * m) / w = (6 / w) * m := by
  rw [mul_comm 6 m, Nat.mul_div_assoc m hw, mul_comm]

/-- The phase counts in the four ordinary cusp widths, evaluated by divisor sums. -/
theorem levelSixUnitPhaseCounts_eq_divisorSums {m : ℕ} (hm : 0 < m) :
    (levelSixUnitPhaseCount (6 * m) 1 : ℤ) =
      12 * S 1 m - 16 * S 2 m - 18 * S 3 m + 24 * S 6 m ∧
    (levelSixUnitPhaseCount (6 * m) 2 : ℤ) = 4 * S 1 m - 6 * S 3 m ∧
    (levelSixUnitPhaseCount (6 * m) 3 : ℤ) = 6 * S 1 m - 8 * S 2 m ∧
    (levelSixUnitPhaseCount (6 * m) 6 : ℤ) = 2 * S 1 m := by
  have hn : 6 * m ≠ 0 := mul_ne_zero (by decide) hm.ne'
  have phase {w : ℕ} (hw : w ≠ 0) (hdvd : w ∣ 6) :
      (levelSixUnitPhaseCount (6 * m) w : ℤ) =
        (Nat.totient w : ℤ) * ∑ x ∈ ((6 / w) * m).divisorsAntidiagonal.filter (phaseAllowed w),
          (x.2 : ℤ) := by
    rw [phaseCount_eq_sum hn hw (dvd_mul_of_dvd_left hdvd _), six_mul_div_width m hdvd]
  have hσ₂ := sigma_mul_prime (by decide : Nat.Prime 2) hm.ne'
  have hσ₃ := sigma_mul_prime (by decide : Nat.Prime 3) hm.ne'
  have hσ₂₃ := sigma_mul_prime (by decide : Nat.Prime 2) (mul_ne_zero (by decide : 3 ≠ 0) hm.ne')
  have hs₂₃ := divisorSumAt_mul_prime (by decide : Nat.Prime 3) hm.ne' (by decide : Nat.Coprime 2 3)
  have hs₃₂ := divisorSumAt_mul_prime (by decide : Nat.Prime 2) hm.ne' (by decide : Nat.Coprime 3 2)
  have hσ₆ : (σ₁ (6 * m) : ℤ) = 12 * S 1 m - 8 * S 2 m - 9 * S 3 m + 6 * S 6 m := by
    rw [show 6 * m = 2 * (3 * m) by ring, hσ₂₃, hσ₃, hs₂₃, divisorSumAt_one]
    norm_num
    ring
  have hc₄ : S 4 (6 * m) = S 2 (3 * m) := by
    simpa only [show 2 * (3 * m) = 6 * m by ring] using
      divisorSumAt_mul_cancel (by decide : 0 < 2) 2 (3 * m)
  have hc₉ : S 9 (6 * m) = S 3 (2 * m) := by
    simpa only [show 3 * (2 * m) = 6 * m by ring] using
      divisorSumAt_mul_cancel (by decide : 0 < 3) 3 (2 * m)
  have hc₃₆ : S 36 (6 * m) = S 6 m := divisorSumAt_mul_cancel (by decide : 0 < 6) 6 m
  have hc₉' : S 9 (3 * m) = S 3 m := divisorSumAt_mul_cancel (by decide : 0 < 3) 3 m
  have hc₄' : S 4 (2 * m) = S 2 m := divisorSumAt_mul_cancel (by decide : 0 < 2) 2 m
  constructor
  · rw [phase (w := 1) (by decide) (by decide)]
    change (Nat.totient 1 : ℤ) * ∑ x ∈ (6 * m).divisorsAntidiagonal.filter (phaseAllowed 1),
      (x.2 : ℤ) = _
    rw [sum_allowed hn, hσ₆]
    norm_num
    rw [hc₄, hc₉, hc₃₆, hs₂₃, hs₃₂]
    norm_num
    ring
  constructor
  · rw [phase (w := 2) (by decide) (by decide)]
    change (Nat.totient 2 : ℤ) * ∑ x ∈ (3 * m).divisorsAntidiagonal.filter (phaseAllowed 2),
      (x.2 : ℤ) = _
    rw [sum_allowed (mul_ne_zero (by decide) hm.ne'), hσ₃, divisorSumAt_one]
    norm_num
    rw [hc₉']
    ring
  constructor
  · rw [phase (w := 3) (by decide) (by decide)]
    change (Nat.totient 3 : ℤ) * ∑ x ∈ (2 * m).divisorsAntidiagonal.filter (phaseAllowed 3),
      (x.2 : ℤ) = _
    rw [sum_allowed (mul_ne_zero (by decide) hm.ne'), hσ₂, divisorSumAt_one]
    norm_num [show Nat.totient 3 = 2 by decide]
    rw [hc₄']
    ring
  · rw [phase (w := 6) (by decide) (by decide)]
    simp only [show 6 / 6 = 1 by decide, one_mul]
    rw [sum_allowed hm.ne', divisorSumAt_one]
    norm_num [show Nat.totient 6 = 2 by decide]

/-- The signed ordinary cusp count equals an explicit linear combination
of divisor sums. Each shifted sum is zero off its divisibility support. -/
theorem levelSixUnitPhaseCount_signed_eq_divisorSums {m : ℕ} (hm : 0 < m) :
    5 * (levelSixUnitPhaseCount (6 * m) 2 : ℤ) + 7 * (levelSixUnitPhaseCount (6 * m) 3 : ℤ) -
      11 * (levelSixUnitPhaseCount (6 * m) 6 : ℤ) - (levelSixUnitPhaseCount (6 * m) 1 : ℤ) =
    28 * S 1 m - 40 * S 2 m - 12 * S 3 m - 24 * S 6 m := by
  obtain ⟨h₁, h₂, h₃, h₆⟩ := levelSixUnitPhaseCounts_eq_divisorSums hm
  rw [h₁, h₂, h₃, h₆]
  ring

end NewmanParity
