module

public import NewmanParity.Indicators
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-!
# The admissibility series and the odd-square theta series
-/

public section

open scoped Nat BigOperators

namespace NewmanParity

/-- The formal theta series with a term at every positive odd square. -/
def oddSquareTheta : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun n ↦ if Odd n ∧ IsSquare n then 1 else 0

@[simp] theorem coeff_oddSquareTheta (n : ℕ) :
    oddSquareTheta.coeff n = if Odd n ∧ IsSquare n then 1 else 0 := by
  simp [oddSquareTheta]

/-- The part of a natural number left after removing its factors of two and three. -/
def sixFree (n : ℕ) : ℕ := ordCompl[3] (ordCompl[2] n)

private theorem sixFree_pos {n : ℕ} (h : n ≠ 0) : 0 < sixFree n :=
  Nat.ordCompl_pos 3 (Nat.ordCompl_pos 2 h).ne'

private theorem coprime_six_iff {n : ℕ} : n.Coprime 6 ↔ ¬2 ∣ n ∧ ¬3 ∣ n := by
  rw [show (6 : ℕ) = 2 * 3 by decide, Nat.coprime_mul_iff_right, Nat.coprime_comm (n := n),
    Nat.coprime_comm (n := n), Nat.prime_two.coprime_iff_not_dvd,
    Nat.prime_three.coprime_iff_not_dvd]

/-- Divisors coprime to six are exactly the divisors of the six-free part. -/
theorem divisors_filter_coprime_six (n : ℕ) :
    n.divisors.filter (fun m ↦ m.Coprime 6) = (sixFree n).divisors := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [sixFree]
  have h2 := (Nat.ordCompl_pos 2 hn).ne'
  have h6 := (sixFree_pos hn).ne'
  have h3d := Nat.ordCompl_dvd (ordCompl[2] n) 3
  have h6d := h3d.trans (Nat.ordCompl_dvd n 2)
  ext m
  simp only [Finset.mem_filter, Nat.mem_divisors, coprime_six_iff]
  constructor
  · rintro ⟨⟨hm, _⟩, hm2, hm3⟩
    exact ⟨Nat.dvd_ordCompl_of_dvd_not_dvd (Nat.dvd_ordCompl_of_dvd_not_dvd hm hm2) hm3, h6⟩
  · rintro ⟨hm, _⟩
    refine ⟨⟨hm.trans h6d, hn⟩, ?_, ?_⟩
    · exact fun h ↦ Nat.not_dvd_ordCompl Nat.prime_two hn (h.trans (hm.trans h3d))
    · exact fun h ↦ Nat.not_dvd_ordCompl Nat.prime_three h2 (h.trans hm)

private theorem sixFree_mul_two (n : ℕ) : sixFree (2 * n) = sixFree n := by
  unfold sixFree
  have he : ordCompl[2] (2 * n) = ordCompl[2] n := by
    simpa only [pow_one] using Nat.ordCompl_self_pow_mul n 1 Nat.prime_two
  rw [he]

private theorem sixFree_of_odd {n : ℕ} (hn : Odd n) : sixFree n = ordCompl[3] n := by
  have h2 : ¬2 ∣ n := fun h ↦ (Nat.not_even_iff_odd.mpr hn) (even_iff_two_dvd.mpr h)
  unfold sixFree
  rw [(Nat.ordCompl_eq_self_iff_zero_or_not_dvd n Nat.prime_two).mpr (Or.inr h2)]

private theorem cast_card_divisors_ne_zero_iff_isSquare {n : ℕ} (hn : n ≠ 0) :
    (n.divisors.card : ZMod 2) ≠ 0 ↔ IsSquare n := by
  rw [Nat.card_divisors hn, Nat.cast_prod, Finset.prod_ne_zero_iff,
    Nat.isSquare_iff_even_factorization]
  simp only [ZMod.natCast_ne_zero_iff_odd, Nat.odd_add_one]
  constructor
  · intro h p hp
    by_cases hm : p ∈ n.primeFactors
    · exact (Nat.not_odd_iff_even).mp (h p hm)
    · have hd : ¬p ∣ n := fun hd ↦ hm (Nat.mem_primeFactors.mpr ⟨hp, hd, hn⟩)
      simp [Nat.factorization_eq_zero_of_not_dvd hd]
  · intro h p hp
    exact (Nat.not_odd_iff_even).mpr (h p (Nat.prime_of_mem_primeFactors hp))

private theorem cast_card_divisors_eq_ite {n : ℕ} (hn : n ≠ 0) :
    (n.divisors.card : ZMod 2) = if IsSquare n then 1 else 0 := by
  have h := cast_card_divisors_ne_zero_iff_isSquare hn
  by_cases hs : IsSquare n
  · simpa [hs] using (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ (h.mpr hs)
  · simpa [hs] using not_not.mp (mt h.mp hs)

private theorem isSquare_iff_even_factorization_and_ordCompl {n p : ℕ} (hp : p.Prime) :
    IsSquare n ↔ Even (n.factorization p) ∧ IsSquare (ordCompl[p] n) := by
  constructor
  · intro hs
    refine ⟨(Nat.isSquare_iff_even_factorization.mp hs) p hp, ?_⟩
    obtain ⟨m, hm⟩ := hs
    refine ⟨ordCompl[p] m, ?_⟩
    rw [hm, Nat.ordCompl_mul]
  · rintro ⟨⟨i, hi⟩, ⟨k, hk⟩⟩
    refine ⟨p ^ i * k, ?_⟩
    calc
      n = p ^ n.factorization p * ordCompl[p] n := (Nat.ordProj_mul_ordCompl_eq_self n p).symm
      _ = (p ^ i * k) * (p ^ i * k) := by rw [hk, hi, Nat.pow_add]; ac_rfl

private theorem coeff_theta_add_dilate_three_of_odd {n : ℕ} (hn : Odd n) :
    (oddSquareTheta + dilate 3 oddSquareTheta).coeff n =
      if IsSquare (ordCompl[3] n) then 1 else 0 := by
  have hp := Nat.prime_three
  rw [map_add, coeff_oddSquareTheta, coeff_dilate (d := 3) (by decide)]
  have he := isSquare_iff_even_factorization_and_ordCompl (n := n) hp
  by_cases h3 : 3 ∣ n
  · have hnd : Odd (n / 3) := (Nat.odd_mul.mp ((Nat.div_mul_cancel h3).symm ▸ hn)).1
    have hv : (n / 3).factorization 3 = n.factorization 3 - 1 := by
      rw [Nat.factorization_div h3, Finsupp.tsub_apply, hp.factorization_self]
    have hn0 : n ≠ 0 := fun h ↦ by simp [h] at hn
    have hj := (hp.dvd_iff_one_le_factorization hn0).mp h3
    have htog : Even (n.factorization 3 - 1) ↔ ¬ Even (n.factorization 3) := by
      have hadd : n.factorization 3 - 1 + 1 = n.factorization 3 := by omega
      rw [← not_iff_not, not_not, ← Nat.even_add_one, hadd]
    have he' := isSquare_iff_even_factorization_and_ordCompl (n := n / 3) hp
    rw [Nat.ordCompl_div_of_dvd hp h3, hv, htog] at he'
    by_cases hw : IsSquare (ordCompl[3] n) <;> by_cases hj' : Even (n.factorization 3) <;>
      simp [h3, hn, hnd, he, he', hw, hj']
  · have hz := Nat.factorization_eq_zero_of_not_dvd h3
    have heq : IsSquare n ↔ IsSquare (ordCompl[3] n) :=
      he.trans (and_iff_right (hz ▸ (by decide : Even (0 : ℕ))))
    simp only [h3, ite_false, add_zero, hn, true_and, heq]

private theorem coeff_theta_add_dilate_three_of_even {n : ℕ} (hn : Even n) :
    (oddSquareTheta + dilate 3 oddSquareTheta).coeff n = 0 := by
  have hno : ¬Odd n := Nat.not_odd_iff_even.mpr hn
  rw [map_add, coeff_oddSquareTheta, coeff_dilate (d := 3) (by decide)]
  by_cases h3 : 3 ∣ n
  · have hnd : ¬Odd (n / 3) := fun hd ↦ hno <| by
      simpa [Nat.div_mul_cancel h3] using hd.mul (by decide : Odd (3 : ℕ))
    simp [hno, h3, hnd]
  · simp [hno, h3]

private theorem pow_two_eq_dilate (f : PowerSeries (ZMod 2)) : f ^ 2 = dilate 2 f := by
  have hf : frobenius (ZMod 2) 2 = RingHom.id _ := by
    ext a
    exact (by decide : ∀ x : ZMod 2, x ^ 2 = x) a
  rw [dilate_eq_expand (by decide), ← PowerSeries.map_frobenius_expand 2 (by decide), hf]
  exact congrFun PowerSeries.map_id _


private theorem artin_schreier_of_coeff (e : PowerSeries (ZMod 2))
    (hc : ∀ n, e.coeff n = ((sixFree n).divisors.card : ZMod 2)) :
    e ^ 2 + e = oddSquareTheta + dilate 3 oddSquareTheta := by
  ext n
  rw [pow_two_eq_dilate, map_add, coeff_dilate (d := 2) (by decide)]
  rcases Nat.even_or_odd n with he | ho
  · have h2 := even_iff_two_dvd.mp he
    rw [coeff_theta_add_dilate_three_of_even he, ite_eq_left h2, hc, hc]
    obtain ⟨k, rfl⟩ := h2
    rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2), sixFree_mul_two,
      CharTwo.add_self_eq_zero]
  · have h2 : ¬2 ∣ n := fun h ↦ Nat.not_even_iff_odd.mpr ho (even_iff_two_dvd.mpr h)
    have hn : n ≠ 0 := fun h ↦ by simp [h] at ho
    rw [coeff_theta_add_dilate_three_of_odd ho, ite_eq_right h2, zero_add, hc,
      sixFree_of_odd ho, cast_card_divisors_eq_ite (Nat.ordCompl_pos 3 hn).ne']


/-- In characteristic two, an Artin–Schreier equation determines at most one
power series with zero constant coefficient. -/
theorem eq_of_pow_two_add_eq_of_coeff_zero {f g : PowerSeries (ZMod 2)}
    (hf : f.coeff 0 = 0) (hg : g.coeff 0 = 0) (h : f ^ 2 + f = g ^ 2 + g) : f = g := by
  have hpow : (f + g) ^ 2 = f ^ 2 + g ^ 2 := by
    simp only [pow_two_eq_dilate, dilate_eq_expand (d := 2) (by decide), map_add]
  have hm : (f + g) * (f + g + 1) = 0 := calc
    _ = (f + g) ^ 2 + (f + g) := by rw [mul_add, pow_two, mul_one]
    _ = (f ^ 2 + f) + (g ^ 2 + g) := by rw [hpow]; ac_rfl
    _ = 0 := by
      rw [h]
      ext n
      simp only [map_add, map_zero, CharTwo.add_self_eq_zero]
  rcases mul_eq_zero.mp hm with h0 | h1
  · ext n
    apply CharTwo.add_eq_zero.mp
    simpa only [map_add, map_zero] using congrArg (PowerSeries.coeff n) h0
  · have h01 := congrArg (PowerSeries.coeff 0) h1
    simp [map_add, hf, hg] at h01


/-- The admissibility series satisfies the Artin–Schreier equation whose
right-hand side is the sum of the odd-square theta series and its dilation
by three. -/
theorem admissibilitySeries_artin_schreier :
    admissibilitySeries ^ 2 + admissibilitySeries = oddSquareTheta + dilate 3 oddSquareTheta := by
  apply artin_schreier_of_coeff
  intro n
  rw [coeff_admissibilitySeries_eq_card, divisors_filter_coprime_six]

end NewmanParity
