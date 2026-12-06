module

public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.ZMod.Basic

/-!
# Lambert series and their first nonzero coefficients
-/

public section

open scoped BigOperators

namespace NewmanParity

/-- The Lambert transform with the inner index restricted to values coprime to `D`.
The constant coefficient is zero, and the coefficient of positive `n` is the
sum over divisors `m` of `n` for which `n / m` is coprime to `D`. -/
def lambert (D : ℕ) (c : ℕ → ZMod 2) : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun n ↦ ∑ m ∈ n.divisors, if (n / m).Coprime D then c m else 0

@[simp] theorem coeff_lambert (D : ℕ) (c : ℕ → ZMod 2) (n : ℕ) :
    (lambert D c).coeff n = ∑ m ∈ n.divisors, if (n / m).Coprime D then c m else 0 := by
  simp [lambert]

/-- The coefficient of degree zero is not part of the Lambert sum. -/
@[simp] theorem coeff_zero_lambert (D : ℕ) (c : ℕ → ZMod 2) :
    (lambert D c).coeff 0 = 0 := by simp

/-- Positive support of a sequence indexed by natural numbers. -/
def positiveSupport (c : ℕ → ZMod 2) : Set ℕ := {n | 0 < n ∧ c n ≠ 0}

@[simp] theorem mem_positiveSupport {c : ℕ → ZMod 2} {n : ℕ} :
    n ∈ positiveSupport c ↔ 0 < n ∧ c n ≠ 0 := Iff.rfl

/-- Exponents with nonzero coefficient in a power series. -/
def seriesSupport (f : PowerSeries (ZMod 2)) : Set ℕ := {n | f.coeff n ≠ 0}

@[simp] theorem mem_seriesSupport {f : PowerSeries (ZMod 2)} {n : ℕ} :
    n ∈ seriesSupport f ↔ f.coeff n ≠ 0 := Iff.rfl

private theorem pos_le_of_mem_divisors {m n : ℕ} (hm : m ∈ n.divisors) :
    0 < m ∧ m ≤ n := by
  obtain ⟨hmn, hn⟩ := Nat.mem_divisors.mp hm
  have hn' := Nat.pos_of_ne_zero hn
  exact ⟨Nat.pos_of_dvd_of_pos hmn hn', Nat.le_of_dvd hn' hmn⟩

/-- The diagonal of the Lambert transform is one: when all earlier positive
input coefficients vanish, the coefficient of degree `n` is `c n`. -/
theorem coeff_lambert_eq_of_vanishes_below {D n : ℕ} {c : ℕ → ZMod 2}
    (hn : 0 < n) (hc : ∀ m, 0 < m → m < n → c m = 0) :
    (lambert D c).coeff n = c n := by
  rw [coeff_lambert, Finset.sum_eq_single n]
  · simp [Nat.div_self hn]
  · intro m hm hmn
    obtain ⟨hm', hle⟩ := pos_le_of_mem_divisors hm
    rw [hc m hm' (lt_of_le_of_ne hle hmn)]
    split <;> rfl
  · exact fun h ↦ (h (Nat.mem_divisors_self _ (Nat.ne_of_gt hn))).elim

/-- Vanishing on an initial interval is both preserved and reflected by the
Lambert transform (the input at degree zero is not used). -/
theorem lambert_vanishes_below_iff {D r : ℕ} {c : ℕ → ZMod 2} :
    (∀ n, n < r → (lambert D c).coeff n = 0) ↔
      ∀ n, 0 < n → n < r → c n = 0 := by
  constructor
  · intro h n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn hnr
      rw [← coeff_lambert_eq_of_vanishes_below (D := D) (c := c) hn
        (fun m hm hmn ↦ ih m hmn hm (lt_trans hmn hnr))]
      exact h n hnr
  · intro h n hnr
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact coeff_zero_lambert _ _
    · rw [coeff_lambert_eq_of_vanishes_below hn (fun m hm hmn ↦ h m hm (lt_trans hmn hnr))]
      exact h n hn hnr

/-- The first nonzero exponent in the Lambert transform is exactly the least
positive index with nonzero input. -/
theorem isLeast_seriesSupport_lambert_iff {D r : ℕ} {c : ℕ → ZMod 2} :
    IsLeast (seriesSupport (lambert D c)) r ↔ IsLeast (positiveSupport c) r := by
  constructor
  · rintro ⟨hr, hmin⟩
    have hn : 0 < r := by
      by_contra! hn
      have h : r = 0 := Nat.eq_zero_of_le_zero hn
      subst r
      exact hr (coeff_zero_lambert _ _)
    have hpre : ∀ n, n < r → (lambert D c).coeff n = 0 := by
      intro n hnr
      by_contra h
      exact (not_le_of_gt hnr) (hmin h)
    have hcz := (lambert_vanishes_below_iff (D := D) (r := r) (c := c)).mp hpre
    refine ⟨⟨hn, ?_⟩, ?_⟩
    · rw [← coeff_lambert_eq_of_vanishes_below (D := D) hn hcz]
      exact hr
    · intro n hn'
      exact le_of_not_gt fun hnr ↦ hn'.2 (hcz n hn'.1 hnr)
  · rintro ⟨⟨hrpos, hr⟩, hmin⟩
    have hcz : ∀ n, 0 < n → n < r → c n = 0 := by
      intro n hn hnr
      by_contra h
      exact (not_le_of_gt hnr) (hmin ⟨hn, h⟩)
    have hpre := (lambert_vanishes_below_iff (D := D) (r := r) (c := c)).mpr hcz
    constructor
    · change (lambert D c).coeff r ≠ 0
      rwa [coeff_lambert_eq_of_vanishes_below hrpos hcz]
    · intro n hn
      exact le_of_not_gt fun hnr ↦ hn (hpre n hnr)

/-- The transform is additive in its input sequence. -/
theorem lambert_add (D : ℕ) (a b : ℕ → ZMod 2) :
    lambert D (a + b) = lambert D a + lambert D b := by
  ext n
  simp only [map_add, coeff_lambert, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  split
  · rfl
  · simp

/-- The power-series order agrees with the least supported degree, with the
zero series having no such degree. -/
theorem order_eq_iff_isLeast_seriesSupport {f : PowerSeries (ZMod 2)} {r : ℕ} :
    f.order = r ↔ IsLeast (seriesSupport f) r := by
  rw [PowerSeries.order_eq_nat]
  constructor
  · rintro ⟨hr, hz⟩
    exact ⟨hr, fun _ hn ↦ le_of_not_gt fun hlt ↦ hn (hz _ hlt)⟩
  · rintro ⟨hr, hle⟩
    exact ⟨hr, fun _ hlt ↦ by
      by_contra hn
      exact (not_le_of_gt hlt) (hle hn)⟩

/-- Dilation from `q` to `q^d` for positive `d`. The value at `d = 0` is set
separately so a sum indexed by a finite set of positive divisors needs no
proof argument in each summand. -/
noncomputable def dilate (d : ℕ) (f : PowerSeries (ZMod 2)) : PowerSeries (ZMod 2) :=
  if hd : d = 0 then 0 else f.expand d hd

@[simp] theorem dilate_one (f : PowerSeries (ZMod 2)) : dilate 1 f = f := by
  simp [dilate]

theorem coeff_dilate {d n : ℕ} (hd : d ≠ 0) (f : PowerSeries (ZMod 2)) :
    (dilate d f).coeff n = if d ∣ n then f.coeff (n / d) else 0 := by
  simp [dilate, hd, PowerSeries.coeff_expand]

/-- Dilation by a positive factor is substitution of `q^d` for `q`. -/
theorem dilate_eq_expand {d : ℕ} (hd : d ≠ 0) (f : PowerSeries (ZMod 2)) :
    dilate d f = f.expand d hd := by
  simp [dilate, hd]

private theorem filter_divisors_dvd_div_eq {n d : ℕ} (hn : 0 < n) (hdn : d ∣ n) :
    n.divisors.filter (fun m ↦ d ∣ n / m) = (n / d).divisors := by
  have hd : 0 < d := Nat.pos_of_dvd_of_pos hdn hn
  have hnd : n / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn hdn) hd).ne'
  ext m
  simp only [Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hm, _⟩, hdm⟩
    rw [Nat.dvd_div_iff_mul_dvd hm] at hdm
    exact ⟨(Nat.dvd_div_iff_mul_dvd hdn).mpr (by simpa [Nat.mul_comm] using hdm), hnd⟩
  · rintro ⟨hm, _⟩
    have hmn : m ∣ n := hm.trans (Nat.div_dvd_of_dvd hdn)
    refine ⟨⟨hmn, hn.ne'⟩, (Nat.dvd_div_iff_mul_dvd hmn).mpr ?_⟩
    simpa [Nat.mul_comm] using (Nat.dvd_div_iff_mul_dvd hdn).mp hm

private theorem coeff_dilate_lambert_one (a : ℕ → ZMod 2) {n d : ℕ}
    (hn : 0 < n) (hd : d ≠ 0) :
    (dilate d (lambert 1 a)).coeff n =
      ∑ m ∈ n.divisors, if d ∣ n / m then a m else 0 := by
  rw [coeff_dilate hd]
  by_cases hdn : d ∣ n
  · have hc : (lambert 1 a).coeff (n / d) = ∑ m ∈ (n / d).divisors, a m := by simp
    rw [ite_eq_left hdn, hc]
    symm
    rw [← Finset.sum_filter, filter_divisors_dvd_div_eq hn hdn]
  · simp only [hdn, ite_false]
    symm
    apply Finset.sum_eq_zero
    intro m hm
    refine ite_eq_right fun hdm ↦ hdn ?_
    exact hdm.trans (Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hm).1)

private theorem cast_card_divisors_of_squarefree {n : ℕ} (hn : Squarefree n) :
    (n.divisors.card : ZMod 2) = if n = 1 then 1 else 0 := by
  split_ifs with hn1
  · subst n
    simp [Nat.divisors_one]
  · obtain ⟨p, hp⟩ : n.primeFactors.Nonempty := by
      apply Finset.nonempty_iff_ne_empty.mpr
      intro he
      exact (Nat.primeFactors_eq_empty.mp he).elim hn.ne_zero hn1
    rw [Nat.card_divisors hn.ne_zero, Nat.cast_prod]
    apply Finset.prod_eq_zero hp
    have he : n.factorization p = 1 := Nat.factorization_eq_one_of_squarefree hn
      (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
    rw [he]
    decide

private theorem sum_dvd_of_squarefree {D : ℕ} (hD : Squarefree D) (v : ℕ) (b : ZMod 2) :
    (∑ d ∈ D.divisors, if d ∣ v then b else 0) = if v.Coprime D then b else 0 := by
  have hg : (D.divisors.filter (fun d ↦ d ∣ v)) = (v.gcd D).divisors := by
    ext d
    simp [Nat.mem_divisors, hD.ne_zero, Nat.gcd_ne_zero_right hD.ne_zero,
      Nat.dvd_gcd_iff, and_comm]
  have hsf := hD.squarefree_of_dvd (Nat.gcd_dvd_right v D)
  rw [← Finset.sum_filter, hg, Finset.sum_const, nsmul_eq_mul,
    cast_card_divisors_of_squarefree hsf]
  by_cases hc : v.Coprime D <;> simp [hc]

/-- The divisor sum of the unrestricted Lambert series with dilations removes
all inner indices that are not coprime to the square-free parameter `D`. -/
theorem lambert_eq_sum_dilate {D : ℕ} (hD : Squarefree D) (a : ℕ → ZMod 2) :
    lambert D a = ∑ d ∈ D.divisors, dilate d (lambert 1 a) := by
  ext n
  rw [map_sum]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [coeff_zero_lambert]
    symm
    apply Finset.sum_eq_zero
    intro d hd
    have hd0 := (pos_le_of_mem_divisors hd).1.ne'
    simp [coeff_dilate hd0]
  · calc
      _ = ∑ m ∈ n.divisors, ∑ d ∈ D.divisors, if d ∣ n / m then a m else 0 := by
        rw [coeff_lambert]
        apply Finset.sum_congr rfl
        intro m _
        exact (sum_dvd_of_squarefree hD (n / m) (a m)).symm
      _ = ∑ d ∈ D.divisors, ∑ m ∈ n.divisors, if d ∣ n / m then a m else 0 :=
        Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro d hd
        exact (coeff_dilate_lambert_one a hn (pos_le_of_mem_divisors hd).1.ne').symm

/-- Adding a second Lambert series commutes with imposing the coprimality
condition by square-free dilations. -/
theorem lambert_add_eq_add_sum_dilate {D : ℕ} (hD : Squarefree D) (a b : ℕ → ZMod 2) :
    lambert D (a + b) = lambert D b + ∑ d ∈ D.divisors, dilate d (lambert 1 a) := by
  rw [lambert_add, lambert_eq_sum_dilate hD a, add_comm]

/-- The part of the divisor sum with dilation factor strictly greater than one. -/
noncomputable def divisorTail (D : ℕ) (e : PowerSeries (ZMod 2)) : PowerSeries (ZMod 2) :=
  ∑ d ∈ D.divisors.erase 1, dilate d e

/-- Splitting off the dilation of factor one recovers the undilated series. -/
theorem sum_divisors_dilate_eq_add_divisorTail {D : ℕ} (hD : D ≠ 0)
    (e : PowerSeries (ZMod 2)) :
    (∑ d ∈ D.divisors, dilate d e) = e + divisorTail D e := by
  rw [add_comm, divisorTail]
  conv_rhs => rhs; rw [← dilate_one e]
  exact (Finset.sum_erase_add _ (fun d ↦ dilate d e) (Nat.one_mem_divisors.mpr hD)).symm

private theorem coeff_dilate_eq_zero_of_lt {e : PowerSeries (ZMod 2)}
    (he : e.coeff 0 = 0) {n d : ℕ} (hnd : n < d) : (dilate d e).coeff n = 0 := by
  rw [coeff_dilate (Nat.ne_of_gt (Nat.zero_lt_of_lt hnd)), Nat.div_eq_of_lt hnd, he]
  split <;> rfl

private theorem minFac_le_of_mem_erase_divisors {D d : ℕ} (hd : d ∈ D.divisors.erase 1) :
    D.minFac ≤ d := by
  obtain ⟨hd1, hdD⟩ := Finset.mem_erase.mp hd
  have hdpos := (pos_le_of_mem_divisors hdD).1
  exact Nat.minFac_le_of_dvd (by omega) (Nat.mem_divisors.mp hdD).1

/-- None of the nontrivial divisor dilations contributes before the least
prime factor of `D`. -/
theorem coeff_divisorTail_eq_zero {D n : ℕ} (hn : n < D.minFac)
    {e : PowerSeries (ZMod 2)} (he : e.coeff 0 = 0) : (divisorTail D e).coeff n = 0 := by
  rw [divisorTail, map_sum]
  apply Finset.sum_eq_zero
  intro d hd
  exact coeff_dilate_eq_zero_of_lt he (lt_of_lt_of_le hn (minFac_le_of_mem_erase_divisors hd))

/-- At the least prime factor, only the corresponding dilation contributes. -/
theorem coeff_minFac_divisorTail {D : ℕ} (hD : 1 < D)
    {e : PowerSeries (ZMod 2)} (he : e.coeff 0 = 0) :
    (divisorTail D e).coeff D.minFac = e.coeff 1 := by
  have hp := Nat.minFac_prime (by omega : D ≠ 1)
  have hmem : D.minFac ∈ D.divisors.erase 1 :=
    Finset.mem_erase.mpr ⟨hp.ne_one, Nat.mem_divisors.mpr ⟨Nat.minFac_dvd _, by omega⟩⟩
  rw [divisorTail, map_sum, Finset.sum_eq_single_of_mem _ hmem]
  · simp [coeff_dilate hp.ne_zero, Nat.div_self hp.pos]
  · intro d hd hne
    exact coeff_dilate_eq_zero_of_lt he
      (lt_of_le_of_ne (minFac_le_of_mem_erase_divisors hd) (Ne.symm hne))

/-- The order of the nontrivial divisor sum is the least prime factor of `D`
when the original series has order one. -/
theorem order_divisorTail {D : ℕ} (hD : 1 < D) {e : PowerSeries (ZMod 2)}
    (he : e.order = 1) : (divisorTail D e).order = D.minFac := by
  have h := PowerSeries.order_eq_nat.mp he
  have h0 := h.2 0 (by decide)
  exact PowerSeries.order_eq_nat.mpr
    ⟨by simpa [coeff_minFac_divisorTail hD h0] using h.1,
      fun _ hn ↦ coeff_divisorTail_eq_zero hn h0⟩

private theorem order_add_of_lt {f g : PowerSeries (ZMod 2)} {r s : ℕ}
    (hf : f.order = r) (hg : g.order = s) (hrs : r < s) : (f + g).order = r := by
  obtain ⟨hr, hf0⟩ := PowerSeries.order_eq_nat.mp hf
  have hg0 := (PowerSeries.order_eq_nat.mp hg).2
  refine PowerSeries.order_eq_nat.mpr ⟨?_, ?_⟩
  · simpa only [map_add, hg0 r hrs, add_zero] using hr
  · intro n hn
    simp only [map_add, hf0 n hn, hg0 n (lt_trans hn hrs), add_zero]

/-- Distinct finite leading exponents cannot cancel. -/
theorem order_add_of_orders_ne {f g : PowerSeries (ZMod 2)} {r s : ℕ}
    (hf : f.order = r) (hg : g.order = s) (hrs : r ≠ s) : (f + g).order = min r s := by
  rcases lt_or_gt_of_ne hrs with h | h
  · rw [min_eq_left h.le]
    exact order_add_of_lt hf hg h
  · rw [min_eq_right h.le, add_comm]
    exact order_add_of_lt hg hf h

private theorem eq_one_of_nonzero_zmod_two (a : ZMod 2) (ha : a ≠ 0) : a = 1 :=
  (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) a ha

/-- Equal finite leading exponents cancel over `ZMod 2`. This coefficient
statement does not assert nonvanishing of the sum. -/
theorem coeff_add_eq_zero_through_of_orders_eq {f g : PowerSeries (ZMod 2)} {r : ℕ}
    (hf : f.order = r) (hg : g.order = r) {n : ℕ} (hn : n ≤ r) : (f + g).coeff n = 0 := by
  obtain ⟨hrf, hf0⟩ := PowerSeries.order_eq_nat.mp hf
  obtain ⟨hrg, hg0⟩ := PowerSeries.order_eq_nat.mp hg
  rcases lt_or_eq_of_le hn with hlt | rfl
  · simp only [map_add, hf0 n hlt, hg0 n hlt, add_zero]
  · rw [map_add, eq_one_of_nonzero_zmod_two _ hrf, eq_one_of_nonzero_zmod_two _ hrg,
      CharTwo.add_self_eq_zero]

/-- If the sum has a finite first exponent, cancellation of equal leading
terms makes that first exponent strictly larger than the cancelled exponent. -/
theorem lt_of_orders_eq_of_isLeast_add {f g : PowerSeries (ZMod 2)} {r n : ℕ}
    (hf : f.order = r) (hg : g.order = r) (hs : IsLeast (seriesSupport (f + g)) n) :
    r < n := by
  exact lt_of_not_ge fun hnr ↦ hs.1 (coeff_add_eq_zero_through_of_orders_eq hf hg hnr)

end NewmanParity
