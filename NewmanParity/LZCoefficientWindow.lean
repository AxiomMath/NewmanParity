module

public import NewmanParity.EtaSeries
public import NewmanParity.PartitionSeries
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.NormNum

/-!
# The finite coefficient comparison in Lee–Zamorzaev, Proposition 2.1

These are formal series calculations. They do not identify the coefficients
with CM traces, or invoke an analytic modularity or Sturm theorem.
-/

public section

namespace NewmanParity

open PowerSeries

/-- Formal `q g₁`, after removing the simple pole at infinity in equation (6).
The argument gives the coefficients `B(1,d)` at strictly positive `d`. -/
noncomputable def lzRegularTraceSeries {R : Type*} [CommRing R]
    (B : ℕ → R) : PowerSeries R :=
  PowerSeries.mk fun
    | 0 => 1
    | 1 => -2
    | d + 2 => B (d + 1)

@[simp] theorem coeff_lzRegularTraceSeries_zero {R : Type*} [CommRing R] (B : ℕ → R) :
    (lzRegularTraceSeries B).coeff 0 = 1 := coeff_mk _ _

@[simp] theorem coeff_lzRegularTraceSeries_one {R : Type*} [CommRing R] (B : ℕ → R) :
    (lzRegularTraceSeries B).coeff 1 = -2 := coeff_mk _ _

@[simp] theorem coeff_lzRegularTraceSeries_succ {R : Type*} [CommRing R]
    (B : ℕ → R) {d : ℕ} (hd : 0 < d) :
    (lzRegularTraceSeries B).coeff (d + 1) = B d := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  exact coeff_mk _ _

/-- Cancelling the monomial parts in the two eta factors of Proposition 2.1
leaves the same series over the binary field. -/
theorem lz_etaThree_eighth_eq_etaTwentyFour :
    ((etaProduct (ZMod 2)).expand 3 (by decide)) ^ 8 =
      (etaProduct (ZMod 2)).expand 24 (by decide) := by
  have h (f : PowerSeries (ZMod 2)) : f ^ 2 = f.expand 2 (by decide) := by
    have hf : frobenius (ZMod 2) 2 = RingHom.id _ := by
      ext a
      exact (by decide : ∀ x : ZMod 2, x ^ 2 = x) a
    rw [← PowerSeries.map_frobenius_expand 2 (by decide), hf]
    exact congrFun PowerSeries.map_id _
  rw [show (8 : ℕ) = 2 * 2 * 2 by decide, pow_mul, pow_mul, h, h, h]
  rw [← PowerSeries.expand_mul, ← PowerSeries.expand_mul, ← PowerSeries.expand_mul]

private theorem lz_pentagonal_mul_partition :
    (etaProduct (ZMod 2)).expand 24 (by decide) *
      (partitionSeries (ZMod 2)).expand 24 (by decide) = 1 := by
  rw [← map_mul, etaProduct, pentagonalSeries_mul_partitionSeries, map_one]

/-- Euler product step in Proposition 2.2: the congruence for the product
is equivalent to the dilated partition generating function, including its
constant coefficient. -/
theorem lz_product_eq_one_iff (B : ℕ → ZMod 2) :
    lzRegularTraceSeries B * ((etaProduct (ZMod 2)).expand 3 (by decide)) ^ 8 = 1 ↔
      lzRegularTraceSeries B = (partitionSeries (ZMod 2)).expand 24 (by decide) := by
  rw [lz_etaThree_eighth_eq_etaTwentyFour]
  constructor
  · intro h
    calc
      _ = lzRegularTraceSeries B * ((etaProduct (ZMod 2)).expand 24 (by decide) *
              (partitionSeries (ZMod 2)).expand 24 (by decide)) := by
        rw [lz_pentagonal_mul_partition, mul_one]
      _ = _ := by rw [← mul_assoc, h, one_mul]
  · intro h
    rw [h, mul_comm, lz_pentagonal_mul_partition]

/-- At positive discriminants, coefficient extraction after multiplication by
Euler's reciprocal gives the partition index in Proposition 2.2. -/
theorem lz_coeff_of_product_eq_one (B : ℕ → ZMod 2)
    (h : lzRegularTraceSeries B * ((etaProduct (ZMod 2)).expand 3 (by decide)) ^ 8 = 1)
    {d : ℕ} (hd : 0 < d) :
    B d = if 24 ∣ d + 1 then (partitionNumber ((d + 1) / 24) : ZMod 2) else 0 := by
  have e := congrArg (coeff (d + 1)) ((lz_product_eq_one_iff B).mp h)
  simpa only [coeff_lzRegularTraceSeries_succ B hd, coeff_expand, coeff_partitionSeries] using e

private theorem coeff_mul_congr_left_le {R : Type*} [CommRing R]
    {A B : PowerSeries R} (E : PowerSeries R) {N : ℕ}
    (h : ∀ n ≤ N, A.coeff n = B.coeff n) (n : ℕ) (hn : n ≤ N) :
    (A * E).coeff n = (B * E).coeff n := by
  rw [coeff_mul, coeff_mul]
  apply Finset.sum_congr rfl
  intro ij hij
  have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  rw [h _ (by omega)]

private theorem lz_coeff_partitionExpand_66 {n : ℕ} (hn : n ≤ 66) :
    ((partitionSeries (ZMod 2)).expand 24 (by decide)).coeff n =
      if n = 0 ∨ n = 24 then 1 else 0 := by
  rw [coeff_expand]
  by_cases h : 24 ∣ n
  · obtain ⟨k, rfl⟩ := h
    have hk : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk with rfl | rfl | rfl <;> norm_num [partitionNumber_two]
    decide
  · have hn0 : n ≠ 0 := fun he ↦ h (he ▸ dvd_zero _)
    have hn24 : n ≠ 24 := fun he ↦ h (he ▸ dvd_refl _)
    simp [h, hn0, hn24]

/-- The 66 positive coefficients are tested at `q¹, …, q⁶⁶`, with constant
coefficient one. Precisely `B(1,d)` for `1 ≤ d ≤ 65` must be even except
at `d = 23`. This theorem does not certify those CM trace values. -/
theorem lz_coeff_product_window_iff (B : ℕ → ZMod 2) :
    (∀ n ≤ 66, (lzRegularTraceSeries B *
        ((etaProduct (ZMod 2)).expand 3 (by decide)) ^ 8).coeff n =
          (1 : PowerSeries (ZMod 2)).coeff n) ↔
    ∀ d, 0 < d → d ≤ 65 → B d = if d = 23 then 1 else 0 := by
  rw [lz_etaThree_eighth_eq_etaTwentyFour]
  let E := (etaProduct (ZMod 2)).expand 24 (by decide)
  let P := (partitionSeries (ZMod 2)).expand 24 (by decide)
  let G := lzRegularTraceSeries B
  have hEP : E * P = 1 := lz_pentagonal_mul_partition
  have hPE : P * E = 1 := by rw [mul_comm, hEP]
  change (∀ n ≤ 66, (G * E).coeff n = (1 : PowerSeries (ZMod 2)).coeff n) ↔ _
  constructor
  · intro h d hd hd65
    have hh := coeff_mul_congr_left_le P h (d + 1) (by omega)
    rw [mul_assoc, hEP, mul_one, one_mul] at hh
    rw [show G.coeff (d + 1) = B d by exact coeff_lzRegularTraceSeries_succ B hd,
      lz_coeff_partitionExpand_66 (by omega)] at hh
    simpa only [show d + 1 ≠ 0 by omega, false_or, show d + 1 = 24 ↔ d = 23 by omega] using hh
  · intro h
    have hh : ∀ n ≤ 66, G.coeff n = P.coeff n := by
      intro n hn
      change G.coeff n = ((partitionSeries (ZMod 2)).expand 24 (by decide)).coeff n
      rw [lz_coeff_partitionExpand_66 hn]
      obtain rfl | rfl | hn2 : n = 0 ∨ n = 1 ∨ 2 ≤ n := by omega
      · simp [G]
      · simpa [G] using (show (-2 : ZMod 2) = 0 by decide)
      obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
      rw [show G.coeff (d + 1) = B d by exact coeff_lzRegularTraceSeries_succ B (by omega),
        h d (by omega) (by omega)]
      simp only [show d + 1 ≠ 0 by omega, false_or, show d + 1 = 24 ↔ d = 23 by omega]
    intro n hn
    simpa only [hPE] using coeff_mul_congr_left_le E hh n hn

/-- The square support `-d` modulo 24 used by Lee–Zamorzaev. -/
def lzAdmissibleDiscriminant (d : ℕ) : Prop :=
  ∃ r : Fin 24, (d + r.val ^ 2) % 24 = 0

/-- The finite residue test is the integer congruence in the CM orbit definition. -/
theorem lzAdmissibleDiscriminant_iff (d : ℕ) :
    lzAdmissibleDiscriminant d ↔ ∃ b : ℤ, b ^ 2 ≡ -(d : ℤ) [ZMOD 24] := by
  constructor
  · rintro ⟨r, hr⟩
    have hdiv : 24 ∣ d + r.val ^ 2 := Nat.dvd_of_mod_eq_zero hr
    have hcast : (24 : ℤ) ∣ ((d + r.val ^ 2 : ℕ) : ℤ) := Int.natCast_dvd.mpr hdiv
    refine ⟨(r.val : ℤ), Int.modEq_iff_dvd.mpr ?_⟩
    simpa only [Int.natCast_add, Int.natCast_pow, neg_add_rev, sub_eq_add_neg,
      add_comm] using Int.dvd_neg.mpr hcast
  · rintro ⟨b, hb⟩
    have hpos : 0 ≤ b % 24 := Int.emod_nonneg _ (by decide)
    have hlt : (b % 24).toNat < 24 := by
      have := Int.emod_lt_of_pos b (by decide : 0 < (24 : ℤ))
      omega
    let r : Fin 24 := ⟨(b % 24).toNat, hlt⟩
    have hr : (r.val : ℤ) = b % 24 := Int.toNat_of_nonneg hpos
    have he : (r.val : ℤ) ^ 2 ≡ -(d : ℤ) [ZMOD 24] := by
      rw [hr]
      exact ((Int.mod_modEq b 24).pow 2).trans hb
    have hcast : (24 : ℤ) ∣ ((d + r.val ^ 2 : ℕ) : ℤ) := by
      simpa only [Int.natCast_add, Int.natCast_pow, neg_sub, sub_neg_eq_add, add_comm] using
        Int.dvd_neg.mpr he.dvd
    exact ⟨r, Nat.mod_eq_zero_of_dvd (Int.natCast_dvd.mp hcast)⟩

private instance (d : ℕ) : Decidable (lzAdmissibleDiscriminant d) :=
  inferInstanceAs (Decidable (∃ r : Fin 24, (d + r.val ^ 2) % 24 = 0))

/-- Exactly the positive discriminants in the trace window compatible with
square support. This computation is checked by the kernel. -/
theorem lz_supported_discriminants_window (d : ℕ) (hd : 0 < d) (h66 : d ≤ 65) :
    lzAdmissibleDiscriminant d ↔
      d ∈ ({8, 12, 15, 20, 23, 24, 32, 36, 39, 44, 47, 48, 56, 60, 63} : Finset ℕ) := by
  have h : ∀ d : Fin 66, 0 < d.val → (lzAdmissibleDiscriminant d.val ↔
      d.val ∈ ({8, 12, 15, 20, 23, 24, 32, 36, 39, 44, 47, 48, 56, 60, 63} :
        Finset ℕ)) := by decide +kernel
  exact h ⟨d, by omega⟩ hd

end NewmanParity
