module

public import NewmanParity.Partitions
public import NewmanParity.Series

/-! Partition parity indicators and their Lambert series. -/

public section

open scoped BigOperators

namespace NewmanParity

/-- The characteristic function of the positive multipliers coprime to six. -/
def admissibilityIndicator (m : ℕ) : ZMod 2 := if Admissible m then 1 else 0

/-- The reduction of the partition count at an admissible index, and zero elsewhere. -/
noncomputable def oddIndicator (D m : ℕ) : ZMod 2 :=
  if Admissible m then (partitionNumber (progressionIndex D m) : ZMod 2) else 0

/-- The sum of the admissibility and oddness indicators in characteristic two. -/
noncomputable def evenIndicator (D : ℕ) : ℕ → ZMod 2 := admissibilityIndicator + oddIndicator D

/-- The Lambert series encoding admissible odd occurrences. -/
noncomputable def oddLambertSeries (D : ℕ) : PowerSeries (ZMod 2) :=
  lambert D (oddIndicator D)

/-- The unrestricted Lambert series of the admissibility indicator. -/
def admissibilitySeries : PowerSeries (ZMod 2) := lambert 1 admissibilityIndicator

theorem coeff_admissibilitySeries_eq_card (n : ℕ) :
    admissibilitySeries.coeff n = ((n.divisors.filter (fun m ↦ m.Coprime 6)).card : ZMod 2) := by
  rw [admissibilitySeries, coeff_lambert, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro m hm
  have npos := Nat.pos_of_ne_zero (Nat.mem_divisors.mp hm).2
  have mpos := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hm).1 npos
  have ha : Admissible m ↔ m.Coprime 6 := ⟨Admissible.coprime, fun h => by
    simpa only [admissible_iff] using And.intro mpos h⟩
  simp [admissibilityIndicator, ha]

theorem order_admissibilitySeries : admissibilitySeries.order = 1 := by
  change admissibilitySeries.order = ((1 : ℕ) : ENat)
  rw [PowerSeries.order_eq_nat]
  constructor
  · rw [coeff_admissibilitySeries_eq_card]
    decide
  · intro n hn
    have he : n = 0 := by omega
    subst n
    exact coeff_zero_lambert _ _

/-- The Lambert series encoding admissible even occurrences. -/
noncomputable def evenLambertSeries (D : ℕ) : PowerSeries (ZMod 2) :=
  lambert D (evenIndicator D)

private theorem cast_zmod_two_eq_zero (n : ℕ) : (n : ZMod 2) = 0 ↔ n % 2 = 0 := by
  simpa [Nat.ModEq] using ZMod.natCast_eq_natCast_iff n 0 2

private theorem cast_zmod_two_eq_one (n : ℕ) : (n : ZMod 2) = 1 ↔ n % 2 = 1 := by
  simpa [Nat.ModEq] using ZMod.natCast_eq_natCast_iff n 1 2

theorem positiveSupport_oddIndicator (D : ℕ) :
    positiveSupport (oddIndicator D) = ParityMultipliers D 1 := by
  ext m
  by_cases hm : Admissible m
  · have hpos := hm.pos
    simp only [mem_positiveSupport, oddIndicator, hm, ite_true,
      mem_parityMultipliers, true_and, hpos, ne_eq, cast_zmod_two_eq_zero]
    omega
  · simp [oddIndicator, hm]

theorem positiveSupport_evenIndicator (D : ℕ) :
    positiveSupport (evenIndicator D) = ParityMultipliers D 0 := by
  have hneg : -(1 : ZMod 2) = 1 := by decide
  ext m
  by_cases hm : Admissible m
  · have hpos := hm.pos
    simp only [mem_positiveSupport, evenIndicator, Pi.add_apply,
      admissibilityIndicator, oddIndicator, hm, ite_true, mem_parityMultipliers, hpos, true_and]
    rw [add_comm, ne_eq, add_eq_zero_iff_eq_neg, hneg, cast_zmod_two_eq_one]
    omega
  · simp [evenIndicator, admissibilityIndicator, oddIndicator, hm]

theorem order_oddLambertSeries_eq_iff {D m : ℕ} :
    (oddLambertSeries D).order = m ↔ IsLeast (ParityMultipliers D 1) m := by
  rw [order_eq_iff_isLeast_seriesSupport, oddLambertSeries, isLeast_seriesSupport_lambert_iff,
    positiveSupport_oddIndicator]

theorem order_evenLambertSeries_eq_iff {D m : ℕ} :
    (evenLambertSeries D).order = m ↔ IsLeast (ParityMultipliers D 0) m := by
  rw [order_eq_iff_isLeast_seriesSupport, evenLambertSeries, isLeast_seriesSupport_lambert_iff,
    positiveSupport_evenIndicator]

/-- The square-free divisor sum of dilations isolates the even occurrences. -/
theorem evenLambertSeries_eq_add_sum_dilate {D : ℕ} (hD : Squarefree D) :
    evenLambertSeries D = oddLambertSeries D + ∑ d ∈ D.divisors, dilate d admissibilitySeries :=
  lambert_add_eq_add_sum_dilate hD _ _

end NewmanParity
