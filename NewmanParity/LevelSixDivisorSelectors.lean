module

public import NewmanParity.AdmissibilitySeries
import all NewmanParity.AdmissibilitySeries
public import NewmanParity.LevelSixOrientations

/-!
# Divisor selectors at good primes

The divisors eligible for the partition progression are exactly the divisors
of the six-free part. Removing the bad primes leaves the coprimality test
on the complementary divisor unchanged when the discriminant is split.
-/

public section

open scoped Nat

namespace NewmanParity

theorem coprime_six_of_split {d : ℕ} (hd : d ≡ 23 [MOD 24]) : d.Coprime 6 := by
  rw [Nat.coprime_iff_gcd_eq_one,
    (hd.of_dvd (show 6 ∣ 24 by decide)).gcd_eq]
  decide

theorem sixFree_pos_of_ne_zero {n : ℕ} (hn : n ≠ 0) : 0 < sixFree n := by
  unfold sixFree
  exact Nat.ordCompl_pos 3 (Nat.ordCompl_pos 2 hn).ne'

theorem coprime_six_sixFree {n : ℕ} (hn : n ≠ 0) : (sixFree n).Coprime 6 := by
  have hself : sixFree n ∈ (sixFree n).divisors :=
    Nat.mem_divisors.mpr ⟨dvd_refl _, (sixFree_pos_of_ne_zero hn).ne'⟩
  rw [← divisors_filter_coprime_six] at hself
  exact (Finset.mem_filter.mp hself).2

/-- The extension of the complementary divisor from the six-free part to
`n` only introduces factors of two and three. -/
theorem sixFree_complement_coprime_iff {n u d : ℕ} (hu : u ∣ sixFree n)
    (hd : d.Coprime 6) : (n / u).Coprime d ↔ (sixFree n / u).Coprime d := by
  let a := ordProj[2] n
  let b := ordProj[3] (ordCompl[2] n)
  have h₂ : a * ordCompl[2] n = n := Nat.ordProj_mul_ordCompl_eq_self _ _
  have h₃ : b * sixFree n = ordCompl[2] n := Nat.ordProj_mul_ordCompl_eq_self _ _
  have hnf : n = sixFree n * (a * b) := by
    conv_lhs => rw [← h₂, ← h₃]
    ac_rfl
  have hca : a.Coprime d := by
    apply Nat.Coprime.pow_left
    exact hd.symm.coprime_dvd_left (by decide : 2 ∣ 6)
  have hcb : b.Coprime d := by
    apply Nat.Coprime.pow_left
    exact hd.symm.coprime_dvd_left (by decide : 3 ∣ 6)
  have hq : n / u = (sixFree n / u) * (a * b) := by
    conv_lhs => rw [hnf]
    simpa only [Nat.div_one, mul_one] using (Nat.div_mul_div_comm hu (one_dvd (a*b))).symm
  rw [hq, Nat.coprime_mul_iff_left]
  exact and_iff_left (Nat.coprime_mul_iff_left.mpr ⟨hca,hcb⟩)

end NewmanParity
