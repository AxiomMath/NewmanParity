module

public import NewmanParity.JacobiUnitCoefficients
public import NewmanParity.LevelSixUnitPhaseArithmetic
import all NewmanParity.LevelSixUnitPhaseArithmetic
import all NewmanParity.LevelSixUnitTraceCounts
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The boundary correction for the ordinary unit-trace contraction

The elliptic frequencies with square `24m + 1` have Jacobi coefficient one.
They are exactly the signed odd sums of the ordered adjacent factor pairs
of `6m`, so the two infinite-cusp order contributions remove precisely the
nonpositive discriminant terms.
-/

public section

open Complex UpperHalfPlane
open scoped ArithmeticFunction.sigma BigOperators

namespace NewmanParity

private def jacobiUnitWindow (m : ℕ) : Finset ℤ :=
  Finset.Icc (-(m : ℤ) - 12) ((m : ℤ) + 12)

private theorem mem_jacobiUnitWindow {m : ℕ} {r : ℤ} (h : r ^ 2 ≤ 24 * (m : ℤ) + 1) :
    r ∈ jacobiUnitWindow m := by
  rw [jacobiUnitWindow, Finset.mem_Icc]
  constructor
  · by_contra! hlt
    have hp := mul_nonneg (show 0 ≤ -(m : ℤ) - 12 - r by omega)
      (show 0 ≤ (m : ℤ) + 12 - r by omega)
    nlinarith [sq_nonneg (m : ℤ)]
  · by_contra! hlt
    have hp := mul_nonneg (show 0 ≤ r - ((m : ℤ) + 12) by omega)
      (show 0 ≤ r + ((m : ℤ) + 12) by omega)
    nlinarith [sq_nonneg (m : ℤ)]

private def jacobiUnitBoundarySet (m : ℕ) : Finset ℤ :=
  (jacobiUnitWindow m).filter (fun r ↦ r ^ 2 = 24 * (m : ℤ) + 1)

private theorem mem_jacobiUnitBoundarySet {m : ℕ} {r : ℤ} :
    r ∈ jacobiUnitBoundarySet m ↔ r ^ 2 = 24 * (m : ℤ) + 1 := by
  rw [jacobiUnitBoundarySet, Finset.mem_filter]
  exact ⟨And.right, fun h ↦ ⟨mem_jacobiUnitWindow h.le, h⟩⟩

private def levelSixAdjacentPairSet (m : ℕ) : Finset (ℕ × ℕ) :=
  (levelSixUnitBlockPairs (6 * m) 1).filter (fun ad ↦ ad.1 + 1 = ad.2 ∨ ad.2 + 1 = ad.1)

private theorem gcd_eq_one_of_succ {a b : ℕ} (h : a + 1 = b) : Nat.gcd a b = 1 := by
  have hd := Nat.dvd_sub (Nat.gcd_dvd_right a b) (Nat.gcd_dvd_left a b)
  rw [← h, Nat.add_sub_cancel_left] at hd
  simpa only [← h] using Nat.dvd_one.mp hd

private theorem mem_levelSixAdjacentPairSet {m : ℕ} (hm : 0 < m) (a d : ℕ) :
    (a, d) ∈ levelSixAdjacentPairSet m ↔ a * d = 6 * m ∧ (a + 1 = d ∨ d + 1 = a) := by
  rw [levelSixAdjacentPairSet, Finset.mem_filter, levelSixUnitBlockPairs, Finset.mem_filter]
  constructor
  · rintro ⟨⟨_, h, _, _⟩, h'⟩
    exact ⟨h, h'⟩
  · rintro ⟨h, h'⟩
    have had : 0 < a * d := h.symm ▸ Nat.mul_pos (by decide : 0 < 6) hm
    have ha : 0 < a := Nat.pos_of_ne_zero (fun e ↦ by simp [e] at had)
    have hd : 0 < d := Nat.pos_of_ne_zero (fun e ↦ by simp [e] at had)
    have hle₁ := (Nat.le_mul_of_pos_right a hd).trans_eq h
    have hle₂ := (Nat.le_mul_of_pos_left d ha).trans_eq h
    have hg : Nat.gcd a d = 1 := by
      rcases h' with h' | h'
      · exact gcd_eq_one_of_succ h'
      · rw [Nat.gcd_comm]
        exact gcd_eq_one_of_succ h'
    exact ⟨⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle₁),
      Finset.mem_range.mpr (Nat.lt_succ_of_le hle₂)⟩, h, one_dvd _, by simp [hg]⟩, h'⟩

private def signedAdjacentSum (ad : ℕ × ℕ) : ℤ :=
  if ad.1 < ad.2 then (ad.1 : ℤ) + ad.2 else -((ad.1 : ℤ) + ad.2)

private theorem odd_of_boundary {m : ℕ} {r : ℤ} (h : r ^ 2 = 24 * (m : ℤ) + 1) :
    r % 2 = 1 := by
  have hh : (r ^ 2) % 2 = 1 := by omega
  rw [pow_two, Int.mul_emod r r 2] at hh
  have hr : r % 2 = 0 ∨ r % 2 = 1 := by omega
  rcases hr with hr | hr
  · simp [hr] at hh
  · exact hr

private theorem boundary_positive_as_succ_pair {m : ℕ} {r : ℤ}
    (h : r ^ 2 = 24 * (m : ℤ) + 1) (hr : 0 ≤ r) :
    ∃ a : ℕ, a * (a + 1) = 6 * m ∧ (a : ℤ) + (a + 1 : ℕ) = r := by
  let a := (r / 2).toNat
  have ha : ((a : ℕ) : ℤ) = r / 2 := Int.toNat_of_nonneg (by omega)
  have hs : (a : ℤ) + (a + 1 : ℕ) = r := by
    push_cast
    rw [ha]
    have hod := odd_of_boundary h
    omega
  refine ⟨a, ?_, hs⟩
  have hp : (a : ℤ) * ((a : ℤ) + 1) = 6 * (m : ℤ) := by
    push_cast at hs
    rw [← hs] at h
    linarith only [show ((a : ℤ) + ((a : ℤ) + 1)) ^ 2 = 4 * ((a : ℤ) * ((a : ℤ) + 1)) + 1 by ring, h]
  exact_mod_cast hp

/-- The signed boundary frequencies have the same cardinality as the
actual ordered adjacent cusp-block candidates. -/
private theorem jacobiUnitBoundary_card_eq_adjacentCount {m : ℕ} (hm : 0 < m) :
    (jacobiUnitBoundarySet m).card = levelSixUnitAdjacentCount (6 * m) := by
  change (jacobiUnitBoundarySet m).card = (levelSixAdjacentPairSet m).card
  symm
  refine Finset.card_bij (fun ad _ ↦ signedAdjacentSum ad) ?_ ?_ ?_
  · rintro ⟨a, d⟩ ha
    obtain ⟨hprod, had⟩ := (mem_levelSixAdjacentPairSet hm a d).mp ha
    rw [mem_jacobiUnitBoundarySet]
    have hp : (a : ℤ) * d = 6 * (m : ℤ) := by exact_mod_cast hprod
    rcases had with had | had
    · simp only [signedAdjacentSum, Prod.fst, Prod.snd, ite_eq_left (by omega : a < d)]
      have h := congrArg (fun n : ℕ ↦ (n : ℤ)) had
      push_cast at h
      nlinarith [sq_nonneg ((a : ℤ) - d)]
    · simp only [signedAdjacentSum, Prod.fst, Prod.snd, ite_eq_right (by omega : ¬a < d)]
      have h := congrArg (fun n : ℕ ↦ (n : ℤ)) had
      push_cast at h
      nlinarith [sq_nonneg ((a : ℤ) - d)]
  · rintro ⟨a,d⟩ ha ⟨b,e⟩ hb hab
    obtain ⟨_, h₁⟩ := (mem_levelSixAdjacentPairSet hm a d).mp ha
    obtain ⟨_, h₂⟩ := (mem_levelSixAdjacentPairSet hm b e).mp hb
    change (if a < d then (a : ℤ) + d else -((a : ℤ) + d)) =
      (if b < e then (b : ℤ) + e else -((b : ℤ) + e)) at hab
    split at hab <;> split at hab <;> congr 1 <;> omega
  · intro r hr
    have h := mem_jacobiUnitBoundarySet.mp hr
    by_cases hsign : 0 ≤ r
    · obtain ⟨a, ha, has⟩ := boundary_positive_as_succ_pair h hsign
      refine ⟨(a,a+1), (mem_levelSixAdjacentPairSet hm _ _).mpr ⟨ha, Or.inl rfl⟩, ?_⟩
      simpa only [signedAdjacentSum, Nat.lt_succ_self, ite_true] using has
    · have hneg : (-r)^2 = 24 * (m : ℤ) + 1 := by simpa using h
      obtain ⟨a, ha, has⟩ := boundary_positive_as_succ_pair hneg (by omega)
      refine ⟨(a+1,a), (mem_levelSixAdjacentPairSet hm _ _).mpr ⟨by rwa [mul_comm], Or.inr rfl⟩, ?_⟩
      simp only [signedAdjacentSum, show ¬a+1 < a by omega, ite_false]
      omega

/-- Removing the boundary gives exactly the signed positive-discriminant
Jacobi sum required by the ordinary determinant-`6m` contraction. -/
theorem sum_zagierJacobiSixActualCoeff_positive_units {m : ℕ} (hm : 0 < m) :
    ∑ r ∈ (Finset.Icc (-(m : ℤ) - 12) ((m : ℤ) + 12)).filter
      (fun r ↦ Nat.Coprime r.natAbs 6 ∧ r ^ 2 < 24 * (m : ℤ)),
      zagierJacobiSixActualCoeff m r =
      (zagierJacobiSixUnitEisensteinSeries.coeff m : ℂ) - (levelSixUnitAdjacentCount (6 * m) : ℂ) := by
  let f := zagierJacobiSixActualCoeff m
  let B := jacobiUnitBoundarySet m
  let P := (jacobiUnitWindow m).filter (fun r ↦ Nat.Coprime r.natAbs 6 ∧ r ^ 2 < 24 * (m : ℤ))
  have hB : ∑ r ∈ B, f r = (levelSixUnitAdjacentCount (6 * m) : ℂ) := by
    rw [← jacobiUnitBoundary_card_eq_adjacentCount hm]
    change ∑ r ∈ B, f r = (B.card : ℂ)
    rw [show (B.card : ℂ) = ∑ _r ∈ B, (1 : ℂ) by simp]
    apply Finset.sum_congr rfl
    intro r hr
    exact zagierJacobiSixActualCoeff_boundary (mem_jacobiUnitBoundarySet.mp hr)
  have hdisj : Disjoint P B := by
    apply Finset.disjoint_left.mpr
    intro r hp hb
    have hp' := (Finset.mem_filter.mp hp).2.2
    have hb' := mem_jacobiUnitBoundarySet.mp hb
    omega
  have hjoin : P ∪ B = (jacobiUnitWindow m).filter
      (fun r ↦ Nat.Coprime r.natAbs 6 ∧ r ^ 2 ≤ 24 * (m : ℤ) + 1) := by
    ext r
    simp only [P, B, Finset.mem_union, Finset.mem_filter, mem_jacobiUnitBoundarySet]
    constructor
    · rintro (⟨hr, hu, hp⟩ | hb)
      · exact ⟨hr, hu, by omega⟩
      · have hc := (jacobiUnit_iff_square_mod_six r).mpr (by omega)
        exact ⟨mem_jacobiUnitWindow hb.le, hc, hb.le⟩
    · rintro ⟨hr, hu, hp⟩
      by_cases hb : r ^ 2 = 24 * (m : ℤ) + 1
      · exact Or.inr hb
      · have hc := (jacobiUnit_iff_square_mod_six r).mp hu
        exact Or.inl ⟨hr, hu, by omega⟩
  have h := sum_zagierJacobiSixActualCoeff_units m
  change ∑ r ∈ (jacobiUnitWindow m).filter _, f r = _ at h
  rw [← hjoin, Finset.sum_union hdisj, hB] at h
  change ∑ r ∈ P, f r = _
  exact eq_sub_of_add_eq h

/-- The signed divisor-count expression is the negative of the finite sum
of the actual positive-discriminant unit Jacobi coefficients. -/
theorem levelSixUnitTraceComparison {m : ℕ} (hm : 0 < m) :
    (levelSixUnitPhaseCount (6 * m) 1 : ℂ) - 5 * (levelSixUnitPhaseCount (6 * m) 2 : ℂ) -
      7 * (levelSixUnitPhaseCount (6 * m) 3 : ℂ) + 11 * (levelSixUnitPhaseCount (6 * m) 6 : ℂ) +
      (levelSixUnitAdjacentCount (6 * m) : ℂ) =
    -(∑ r ∈ (Finset.Icc (-(m : ℤ) - 12) ((m : ℤ) + 12)).filter
      (fun r ↦ Nat.Coprime r.natAbs 6 ∧ r ^ 2 < 24 * (m : ℤ)),
      zagierJacobiSixActualCoeff m r) := by
  rw [sum_zagierJacobiSixActualCoeff_positive_units hm, coeff_zagierJacobiSixUnitEisensteinSeries hm]
  have h := congrArg (fun z : ℤ ↦ (z : ℂ)) (levelSixUnitPhaseCount_signed_eq_divisorSums hm)
  simp only [levelSixDivisorSumAt, one_dvd, ite_true, Nat.div_one] at h
  push_cast at h ⊢
  linear_combination -h

end NewmanParity
