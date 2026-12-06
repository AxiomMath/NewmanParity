module

public import NewmanParity.EtaSeries
public import NewmanParity.Indicators
public import NewmanParity.PolynomialExamples
import NewmanParity.EtaTruncation
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Order.Filter.Finite
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Truncated expansions at the level-three cusp

The computations use the actual formal eta quotient. We pass to the
quotient of the power series ring by `(X^14)`, where the finite calculations
can be applied without dropping any coefficient of degree at most thirteen.
-/

public section

open scoped LaurentSeries Polynomial
open PowerSeries

namespace NewmanParity

/-- The power series expansion of the reciprocal level-three coordinate. -/
noncomputable def levelThreeTInv (R : Type*) [CommRing R] : PowerSeries R :=
  X * etaRatioInv R ^ 12

/-- The reciprocal power series is the inverse of the actual Laurent coordinate. -/
theorem coe_levelThreeTInv (R : Type*) [Field R] :
    (levelThreeTInv R : LaurentSeries R) = (levelThreeT R)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  unfold levelThreeT levelThreeTInv
  rw [PowerSeries.coe_mul, mul_mul_mul_comm, ← PowerSeries.coe_mul, ← mul_pow,
    etaRatio_mul_etaRatioInv, one_pow, PowerSeries.coe_one, mul_one,
    HahnSeries.ofPowerSeries_X, HahnSeries.single_mul_single]
  simp [HahnSeries.single_zero_one]

/-- The actual reduced eta coordinate has Laurent order `-1`. -/
theorem orderTop_levelThreeT_zmod_two :
    (levelThreeT (ZMod 2)).orderTop = ((-1 : ℤ) : WithTop ℤ) := by
  have hn : levelThreeT (ZMod 2) ≠ 0 :=
    HahnSeries.ne_zero_of_coeff_ne_zero (g := -1) (by simp)
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero hn, order_levelThreeT]

private noncomputable abbrev truncIdeal (k : ℕ) : Ideal (PowerSeries (ZMod 2)) :=
  Ideal.span {X ^ k}

private noncomputable abbrev truncMap (k : ℕ) := Ideal.Quotient.mk (truncIdeal k)

private theorem truncMap_eq_iff {k : ℕ} {a b : PowerSeries (ZMod 2)} :
    truncMap k a = truncMap k b ↔ ∀ n < k, a.coeff n = b.coeff n := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
  simp only [map_sub, sub_eq_zero]

private theorem truncMap_X_pow (k : ℕ) : truncMap k X ^ k = 0 := by
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Set.mem_singleton _)

private theorem truncMap_charP {k : ℕ} (hk : 0 < k) :
    CharP ((PowerSeries (ZMod 2)) ⧸ truncIdeal k) 2 := by
  let : Nontrivial ((PowerSeries (ZMod 2)) ⧸ truncIdeal k) :=
    ⟨⟨truncMap k 1, truncMap k 0, fun h ↦ by
      have h0 := truncMap_eq_iff.mp h 0 hk
      simp at h0⟩⟩
  apply (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr
  let f := (truncMap k).comp (PowerSeries.C (R := ZMod 2))
  rw [← map_natCast f, CharP.cast_eq_zero (ZMod 2) 2, map_zero]

private theorem truncMap_etaProduct_both (k : ℕ) :
    ∃ N : ℕ, 3 ≤ N ∧
      (truncMap k (etaProduct (ZMod 2)) =
        ∏ i ∈ Finset.range N, (1 - (truncMap k X) ^ (i + 1))) ∧
      (truncMap k ((etaProduct (ZMod 2)).expand 3 (by decide)) =
        ∏ i ∈ Finset.range N, (1 - (truncMap k X) ^ (3 * (i + 1)))) := by
  let a : ℕ → PowerSeries (ZMod 2) := fun N ↦ ∏ i ∈ Finset.range N, (1 - X ^ (i + 1))
  have he : ∀ᶠ N in Filter.atTop, ∀ n ∈ Finset.range k,
      (a N).coeff n = (etaProduct (ZMod 2)).coeff n := by
    rw [Filter.eventually_all_finset]
    exact fun n _ ↦ Filter.tendsto_finset_range.eventually
      (coeff_etaProduct_eventually_eq (ZMod 2) n)
  obtain ⟨N, hN, hn⟩ := (Filter.eventually_ge_atTop 3 |>.and he).exists
  refine ⟨N, hN, ?_, ?_⟩
  · have h : truncMap k (etaProduct (ZMod 2)) = truncMap k (a N) :=
      truncMap_eq_iff.mpr fun n hn' ↦ (hn n (Finset.mem_range.mpr hn')).symm
    simpa [a, map_prod] using h
  · let e := PowerSeries.expand (R := ZMod 2) 3 (by decide)
    have h : truncMap k (e (etaProduct (ZMod 2))) = truncMap k (e (a N)) := by
      apply truncMap_eq_iff.mpr
      intro n hn'
      simp only [e, PowerSeries.coeff_expand]
      split_ifs
      · exact (hn _ (Finset.mem_range.mpr ((Nat.div_le_self n 3).trans_lt hn'))).symm
      · rfl
    simpa [a, e, map_prod, PowerSeries.expand_X, ← pow_mul] using h

/-- The actual inverse eta parameter is `q + q^5 + q^9 + q^13` modulo `q^14`. -/
theorem levelThreeTInv_truncation :
    (X : PowerSeries (ZMod 2)) ^ 14 ∣
      levelThreeTInv (ZMod 2) - (X + X ^ 5 + X ^ 9 + X ^ 13) := by
  let := truncMap_charP (by decide : 0 < 14)
  let f := truncMap 14
  let q := f X
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq]
  change f (levelThreeTInv (ZMod 2)) = _
  obtain ⟨N, hN, ha, hb⟩ := truncMap_etaProduct_both 14
  obtain ⟨hu, h⟩ := etaInverse_truncation (q := q) (truncMap_X_pow 14) hN
  simp only [Finset.prod_pow, q, f, ← ha, ← hb] at hu h
  have hmul : levelThreeTInv (ZMod 2) * etaProduct (ZMod 2) ^ 12 =
      X * ((etaProduct (ZMod 2)).expand 3 (by decide)) ^ 12 := by
    rw [levelThreeTInv, mul_assoc, ← mul_pow, etaRatioInv, mul_assoc,
      PowerSeries.invOfUnit_mul _ _ (by simp), mul_one]
  have hmap := congrArg f hmul
  simp only [map_mul, map_pow] at hmap
  rw [h] at hmap
  simpa only [map_add, map_pow] using hu.mul_right_cancel hmap

private noncomputable abbrev cuspInv : PowerSeries (ZMod 2) := levelThreeTInv (ZMod 2)

private noncomputable abbrev cuspNum : PowerSeries (ZMod 2) :=
  cuspInv ^ 5 + cuspInv ^ 9 + cuspInv ^ 17

private noncomputable abbrev cuspDen : PowerSeries (ZMod 2) :=
  1 + cuspInv ^ 5 + cuspInv ^ 8 + cuspInv ^ 9 + cuspInv ^ 12 + cuspInv ^ 17

private theorem constantCoeff_cuspDen : cuspDen.constantCoeff = 1 := by
  simp [levelThreeTInv]

private noncomputable def cuspTerm : PowerSeries (ZMod 2) := cuspNum * cuspDen.invOfUnit 1

private theorem cuspDen_mul_cuspTerm : cuspDen * cuspTerm = cuspNum := by
  rw [cuspTerm, mul_left_comm, mul_invOfUnit _ _ (by simpa using constantCoeff_cuspDen), mul_one]

private theorem truncMap_dilate_admissibilitySeries_five :
    truncMap 14 (dilate 5 admissibilitySeries) = truncMap 14 (X ^ 5 + X ^ 10) := by
  apply truncMap_eq_iff.mpr
  intro n hn
  simp only [coeff_dilate (by decide : (5 : ℕ) ≠ 0), coeff_admissibilitySeries_eq_card,
    PowerSeries.coeff_X_pow, map_add]
  interval_cases n <;> decide

private theorem truncMap_dilate_admissibilitySeries_eq_zero {d : ℕ} (hd : 14 ≤ d) :
    truncMap 14 (dilate d admissibilitySeries) = 0 := by
  rw [← map_zero (truncMap 14)]
  apply truncMap_eq_iff.mpr
  intro n hn
  rw [map_zero, coeff_dilate (by omega : d ≠ 0)]
  rcases eq_or_ne n 0 with rfl | hn₀
  · simp [coeff_admissibilitySeries_eq_card]
  · exact ite_eq_right fun h ↦ (not_le_of_gt (hn.trans_le hd))
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hn₀) h)

private theorem truncMap_cuspTerm :
    truncMap 14 cuspTerm = truncMap 14 (X ^ 5 + X ^ 10 + X ^ 13) := by
  let := truncMap_charP (by decide : 0 < 14)
  let f := truncMap 14
  let q := f X
  have hi : f cuspInv = q + q ^ 5 + q ^ 9 + q ^ 13 := by
    have h := Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr levelThreeTInv_truncation)
    simpa only [map_add, map_pow] using h
  have ⟨hunit, _, hprod, _, _⟩ := collision_truncation_example95
    (q := q) (truncMap_X_pow 14)
  change f cuspTerm = _
  have hm := congrArg f cuspDen_mul_cuspTerm
  simp only [cuspDen, cuspNum, map_mul, map_add, map_pow, map_one, hi] at hm
  simp only [map_add, map_pow]
  exact hunit.mul_left_cancel (hm.trans hprod.symm)

private theorem coe_cuspTerm :
    let t := levelThreeT (ZMod 2)
    (cuspTerm : LaurentSeries (ZMod 2)) =
      (t ^ 12 + t ^ 8 + 1) / (t ^ 17 + t ^ 12 + t ^ 9 + t ^ 8 + t ^ 5 + 1) := by
  let t := levelThreeT (ZMod 2)
  let u := (cuspInv : LaurentSeries (ZMod 2))
  have htn : t ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero (g := -1) (by simp [t])
  have hu : u = t⁻¹ := coe_levelThreeTInv (ZMod 2)
  have hflip (m : ℕ) (hm : m ≤ 17) : t ^ m * u ^ 17 = u ^ (17 - m) := by
    rw [← Nat.add_sub_of_le hm, pow_add, ← mul_assoc, ← mul_pow, hu,
      mul_inv_cancel₀ htn, one_pow, one_mul, Nat.add_sub_cancel_left]
  have hnum : (t ^ 12 + t ^ 8 + 1) * u ^ 17 = (cuspNum : LaurentSeries (ZMod 2)) := by
    rw [add_mul, add_mul, hflip 12 (by decide), hflip 8 (by decide), one_mul]
    simp only [cuspNum, PowerSeries.coe_add, PowerSeries.coe_pow]
    rfl
  have hden : (t ^ 17 + t ^ 12 + t ^ 9 + t ^ 8 + t ^ 5 + 1) * u ^ 17 =
      (cuspDen : LaurentSeries (ZMod 2)) := by
    simp only [add_mul, hflip 17 (by decide), hflip 12 (by decide), hflip 9 (by decide),
      hflip 8 (by decide), hflip 5 (by decide), one_mul, cuspDen,
      PowerSeries.coe_add, PowerSeries.coe_pow, PowerSeries.coe_one]
    rfl
  have hden₀ : (cuspDen : LaurentSeries (ZMod 2)) ≠ 0 := by
    apply HahnSeries.ne_zero_of_coeff_ne_zero (g := (↑(0 : ℕ) : ℤ))
    rw [LaurentSeries.coeff_coe_powerSeries, congrFun PowerSeries.coeff_zero_eq_constantCoeff,
      constantCoeff_cuspDen]
    exact one_ne_zero
  have hden₁ : t ^ 17 + t ^ 12 + t ^ 9 + t ^ 8 + t ^ 5 + 1 ≠ 0 := by
    intro h
    exact hden₀ (hden.symm.trans (by rw [h, zero_mul]))
  have hmul : (cuspDen : LaurentSeries (ZMod 2)) * (cuspTerm : LaurentSeries (ZMod 2)) =
      (cuspNum : LaurentSeries (ZMod 2)) := by rw [← PowerSeries.coe_mul, cuspDen_mul_cuspTerm]
  change _ = (t ^ 12 + t ^ 8 + 1) / (t ^ 17 + t ^ 12 + t ^ 9 + t ^ 8 + t ^ 5 + 1)
  rw [eq_div_iff hden₁]
  apply mul_right_cancel₀ (pow_ne_zero _ (hu ▸ inv_ne_zero htn))
  rw [mul_assoc, hden, hnum, mul_comm, hmul]

/-- The rational expression for the explicit `D = 95` polynomial input,
combined with the three nontrivial divisor terms of the admissibility
series, has order thirteen at the cusp. -/
theorem orderTop_example95_evenRational_add_dilates :
    let t := levelThreeT (ZMod 2)
    ((t ^ 12 + t ^ 8 + 1) / (t ^ 17 + t ^ 12 + t ^ 9 + t ^ 8 + t ^ 5 + 1) +
      (dilate 5 admissibilitySeries : LaurentSeries (ZMod 2)) +
      (dilate 19 admissibilitySeries : LaurentSeries (ZMod 2)) +
      (dilate 95 admissibilitySeries : LaurentSeries (ZMod 2))).orderTop =
        ((13 : ℤ) : WithTop ℤ) := by
  let := truncMap_charP (by decide : 0 < 14)
  let a := cuspTerm + dilate 5 admissibilitySeries + dilate 19 admissibilitySeries +
    dilate 95 admissibilitySeries
  let f := truncMap 14
  let q := f X
  have htr : f a = f (X ^ 13) := by
    have ⟨_, _, _, _, h⟩ := collision_truncation_example95 (q := q) (truncMap_X_pow 14)
    simp only [a, f, map_add, truncMap_cuspTerm, truncMap_dilate_admissibilitySeries_five,
      truncMap_dilate_admissibilitySeries_eq_zero (d := 19) (by decide),
      truncMap_dilate_admissibilitySeries_eq_zero (d := 95) (by decide), add_zero, map_pow]
    exact h
  have hcoeff (n : ℕ) (hn : n < 14) : a.coeff n = if n = 13 then 1 else 0 := by
    rw [truncMap_eq_iff.mp htr n hn, PowerSeries.coeff_X_pow]
  have hcoe : ((a : PowerSeries (ZMod 2)) : LaurentSeries (ZMod 2)).coeff 13 = 1 := by
    change ((a : PowerSeries (ZMod 2)) : LaurentSeries (ZMod 2)).coeff (↑(13 : ℕ) : ℤ) = 1
    rw [LaurentSeries.coeff_coe_powerSeries, hcoeff _ (by decide), ite_eq_left rfl]
  have hnz : (a : LaurentSeries (ZMod 2)) ≠ 0 :=
    HahnSeries.ne_zero_of_coeff_ne_zero (hcoe.symm ▸ one_ne_zero)
  dsimp only
  rw [← coe_cuspTerm, ← PowerSeries.coe_add, ← PowerSeries.coe_add, ← PowerSeries.coe_add]
  change (a : LaurentSeries (ZMod 2)).orderTop = ((13 : ℤ) : WithTop ℤ)
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero hnz]
  congr 1
  apply le_antisymm (HahnSeries.order_le_of_coeff_ne_zero (hcoe.symm ▸ one_ne_zero))
  apply le_of_not_gt
  intro hl
  apply (HahnSeries.leadingCoeff_ne_zero.mpr hnz)
  rw [HahnSeries.leadingCoeff_eq, PowerSeries.coeff_coe]
  split_ifs with hn
  · rfl
  · have hlt : ((a : LaurentSeries (ZMod 2)).order.natAbs) < 13 := by omega
    exact (hcoeff _ (hlt.trans (by decide))).trans (ite_eq_right (by omega))

/-- The degree-five cancellation for the edge polynomial built from the
explicit binary input in the `D = 95` example leaves order thirteen. -/
theorem orderTop_evenEdgeQuotient_example95 :
    let x : (ZMod 2)[X] := Polynomial.X
    let G := edgePolynomial (x ^ 8 + x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 + x + 1)
    let t := levelThreeT (ZMod 2)
    ((evenNumerator G).eval₂ HahnSeries.C t / ((t + 1) * G.eval₂ HahnSeries.C t) +
      (dilate 5 admissibilitySeries : LaurentSeries (ZMod 2)) +
      (dilate 19 admissibilitySeries : LaurentSeries (ZMod 2)) +
      (dilate 95 admissibilitySeries : LaurentSeries (ZMod 2))).orderTop =
        ((13 : ℤ) : WithTop ℤ) := by
  have ⟨hn, hd⟩ := evenRationalPolynomials_example95
  dsimp only at hn hd ⊢
  rw [hn, ← show ((Polynomial.X : (ZMod 2)[X]) + 1).eval₂ HahnSeries.C
    (levelThreeT (ZMod 2)) = levelThreeT (ZMod 2) + 1 by simp, ← Polynomial.eval₂_mul, hd]
  simpa only [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_one,
    Polynomial.eval₂_X] using orderTop_example95_evenRational_add_dilates

end NewmanParity
