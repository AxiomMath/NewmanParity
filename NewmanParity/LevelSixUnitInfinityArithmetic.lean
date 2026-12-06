module

public import NewmanParity.LevelSixUnitInfinityJet
import all NewmanParity.LevelSixUnitInfinityJet
import all NewmanParity.LevelSixUnitCuspPhases
import all NewmanParity.LevelSixDiagonalCuspBlocks
import all NewmanParity.LevelSixUnitTraceCounts

/-!
# Arithmetic form of the two infinity coefficients

We reindex the actual ordinary cusp blocks by their two determinant
factors, retaining the cusp width and the number of allowed phases.
-/

public section

open scoped BigOperators

namespace NewmanParity

private def blockPairsEquiv {n : ℕ} (hn : 0 < n) : LevelSixUnitCuspBlock n ≃
    (Σ i : Fin 4, levelSixUnitBlockPairs n (levelSixCuspWidth i)) where
  toFun B := ⟨B.val.i, ⟨(B.val.a, B.val.d), (block_mem hn).mpr
    ⟨B.val.det_eq, B.val.width_dvd_a, B.property⟩⟩⟩
  invFun := fun ⟨i, ad⟩ ↦ by
    obtain ⟨hdet, hwidth, hcop⟩ := (block_mem hn).mp ad.property
    have ha : 0 < ad.val.1 := Nat.pos_of_ne_zero fun h ↦ hn.ne' (by simpa [h] using hdet.symm)
    have hd : 0 < ad.val.2 := Nat.pos_of_ne_zero fun h ↦ hn.ne' (by simpa [h] using hdet.symm)
    exact ⟨⟨i, ad.val.1, ad.val.2, ha, hd, hdet, hwidth⟩, hcop⟩
  left_inv B := Subtype.ext (LevelSixDeterminantCuspBlock.ext rfl rfl rfl)
  right_inv := fun ⟨_, _⟩ ↦ rfl

private theorem card_blockPhase {n : ℕ} (B : LevelSixUnitCuspBlock n) :
    Nat.card (LevelSixUnitBlockPhase B) = Nat.totient (levelSixCuspWidth B.val.i) * B.val.d := by
  let w := levelSixCuspWidth B.val.i
  let e : Fin B.val.den ≃ Fin (w * B.val.d) := finCongr (Nat.mul_comm _ _)
  let E : LevelSixUnitBlockPhase B ≃ UnitPhase w B.val.d := e.subtypeEquiv (fun _ ↦ Iff.rfl)
  rw [Nat.card_congr E, Nat.card_eq_fintype_card, card_unitPhase]

private theorem finiteBlock_sum {n : ℕ} (i : Fin 4) (c : ℂ) :
    ∑ ad : levelSixUnitBlockPairs n (levelSixCuspWidth i),
      (Nat.totient (levelSixCuspWidth i) * ad.val.2) • c =
    levelSixUnitPhaseCount n (levelSixCuspWidth i) • c := by
  classical
  rw [Finset.sum_coe_sort _ (fun ad : ℕ × ℕ ↦ (_ * ad.2) • c)]
  simp only [levelSixUnitPhaseCount, nsmul_eq_mul, Nat.cast_mul, Nat.cast_sum,
    Finset.mul_sum, Finset.sum_mul, mul_assoc]

private theorem adjacent_sum (n : ℕ) :
    ∑ ad : levelSixUnitBlockPairs n 1,
      (if ad.val.1 + 1 = ad.val.2 ∨ ad.val.2 + 1 = ad.val.1 then (-1 : ℂ) else 0) =
    -(levelSixUnitAdjacentCount n : ℂ) := by
  classical
  rw [Finset.sum_coe_sort _ (fun ad : ℕ × ℕ ↦
    if ad.1 + 1 = ad.2 ∨ ad.2 + 1 = ad.1 then (-1 : ℂ) else 0), ← Finset.sum_filter]
  simp [levelSixUnitAdjacentCount]

/-- The normalized first coefficient is the adjacent width-one count with
negative sign, plus the three finite-cusp corrections. -/
theorem levelSixUnitInfinityLinear_eq_counts {n : ℕ} (hn : 0 < n) :
    levelSixUnitInfinityLinear hn = -(levelSixUnitAdjacentCount n : ℂ) +
      3 * levelSixUnitPhaseCount n 2 + 4 * levelSixUnitPhaseCount n 3 -
      5 * levelSixUnitPhaseCount n 6 := by
  classical
  let := blockFintype hn
  let g (y : Σ i : Fin 4, levelSixUnitBlockPairs n (levelSixCuspWidth i)) : ℂ :=
    if y.1 = 0 then
      if y.2.val.1 + 1 = y.2.val.2 ∨ y.2.val.2 + 1 = y.2.val.1 then -1 else 0
    else (Nat.totient (levelSixCuspWidth y.1) * y.2.val.2) •
      (1 / 2 - levelSixOrdinaryCuspConstant y.1)
  change (∑ B, blockLinearRatio B) = _
  rw [Fintype.sum_equiv (blockPairsEquiv hn) _ g (fun B ↦ by
    change blockLinearRatio B = g ⟨B.val.i, _⟩
    unfold blockLinearRatio g
    by_cases hi : B.val.i = 0
    · rw [ite_eq_left hi, ite_eq_left hi]
      simp [LevelSixDeterminantCuspBlock.den, hi, levelSixCuspWidth]
    · rw [ite_eq_right hi, ite_eq_right hi, card_blockPhase, nsmul_eq_mul])]
  rw [Fintype.sum_sigma]
  change (∑ i : Fin 4, ∑ ad : levelSixUnitBlockPairs n (levelSixCuspWidth i),
    g ⟨i, ad⟩) = _
  calc
    _ = ∑ i : Fin 4,
      if i = 0 then -(levelSixUnitAdjacentCount n : ℂ) else
        levelSixUnitPhaseCount n (levelSixCuspWidth i) • (1 / 2 - levelSixOrdinaryCuspConstant i) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i = 0
      · subst i
        simp only [g, ite_true]
        exact (Fintype.sum_congr _ _ fun ad ↦ by split_ifs <;> rfl).trans (adjacent_sum n)
      · simp only [g, hi, ite_false]
        exact finiteBlock_sum i _
    _ = _ := by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one]
      norm_num [levelSixCuspWidth, levelSixOrdinaryCuspConstant, nsmul_eq_mul]
      ring

private theorem widthOne_sum_swap {n : ℕ} (hn : 0 < n) :
    ∑ ad ∈ levelSixUnitBlockPairs n 1, ad.1 = ∑ ad ∈ levelSixUnitBlockPairs n 1, ad.2 := by
  classical
  have hs (ad : ℕ × ℕ) (h : ad ∈ levelSixUnitBlockPairs n 1) :
      ad.swap ∈ levelSixUnitBlockPairs n 1 := by
    obtain ⟨a,d⟩ := ad
    obtain ⟨he, _, hc⟩ := (block_mem hn).mp h
    exact (block_mem hn).mpr ⟨(mul_comm d a).trans he, one_dvd _, by
      simpa only [Nat.gcd_comm d a] using hc⟩
  apply Finset.sum_bij (fun ad _ ↦ ad.swap)
  · exact hs
  · intro ad _ bd _ h
    exact Prod.swap_injective h
  · intro ad had
    exact ⟨ad.swap, hs ad had, Prod.swap_swap ad⟩
  · intro ad _
    rfl

private theorem blockSum_min_eq_pairs {n : ℕ} (hn : 0 < n) :
    letI := blockFintype hn
    (∑ B : LevelSixUnitCuspBlock n, if B.val.i = 0 then min B.val.a B.val.den else 0) =
      ∑ ad ∈ levelSixUnitBlockPairs n 1, min ad.1 ad.2 := by
  classical
  let := blockFintype hn
  let f (p : Σ i : Fin 4, levelSixUnitBlockPairs n (levelSixCuspWidth i)) : ℕ :=
    if p.1 = 0 then min p.2.val.1 p.2.val.2 else 0
  rw [Fintype.sum_equiv (blockPairsEquiv hn) _ f (fun B ↦ by
    change (if B.val.i = 0 then min B.val.a B.val.den else 0) = f ⟨B.val.i, _⟩
    unfold f
    by_cases hi : B.val.i = 0 <;> simp [hi, LevelSixDeterminantCuspBlock.den, levelSixCuspWidth])]
  rw [Fintype.sum_sigma]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one]
  norm_num [f]
  exact Finset.sum_coe_sort _ (fun ad : ℕ × ℕ ↦ min ad.1 ad.2)

/-- Adding the width-one minima to the geometric infinity pole count gives
exactly two width-one phase counts and one count from each finite cusp. -/
theorem levelSixUnitPoleOrder_add_blockMin {n : ℕ} (hn : 0 < n) :
    levelSixUnitPoleOrder hn + (∑ ad ∈ levelSixUnitBlockPairs n 1, min ad.1 ad.2) =
      2 * levelSixUnitPhaseCount n 1 + levelSixUnitPhaseCount n 2 +
        levelSixUnitPhaseCount n 3 + levelSixUnitPhaseCount n 6 := by
  classical
  let := blockFintype hn
  let f (p : Σ i : Fin 4, levelSixUnitBlockPairs n (levelSixCuspWidth i)) : ℕ :=
    if p.1 = 0 then p.2.val.1 + p.2.val.2 else Nat.totient (levelSixCuspWidth p.1) * p.2.val.2
  rw [← blockSum_min_eq_pairs hn, levelSixUnitPoleOrder, ← Finset.sum_add_distrib]
  rw [Fintype.sum_equiv (blockPairsEquiv hn) _ f (fun B ↦ by
    change blockPole B + (if B.val.i = 0 then min B.val.a B.val.den else 0) = f ⟨B.val.i, _⟩
    unfold blockPole f
    by_cases hi : B.val.i = 0
    · simp only [ite_eq_left hi, max_add_min]
      simp [LevelSixDeterminantCuspBlock.den, hi, levelSixCuspWidth]
    · simp only [ite_eq_right hi, add_zero, card_blockPhase])]
  rw [Fintype.sum_sigma]
  have hw (i : Fin 4) (hi : i ≠ 0) :
      (∑ ad : levelSixUnitBlockPairs n (levelSixCuspWidth i), f ⟨i,ad⟩) =
        levelSixUnitPhaseCount n (levelSixCuspWidth i) := by
    simp only [f, hi, ite_false, Finset.sum_coe_sort, ← Finset.mul_sum, levelSixUnitPhaseCount]
  have h₀ : (∑ ad : levelSixUnitBlockPairs n (levelSixCuspWidth 0), f ⟨0,ad⟩) =
      2 * levelSixUnitPhaseCount n 1 := by
    simp only [f, ite_true]
    rw [Finset.sum_coe_sort _ (fun ad : ℕ × ℕ ↦ ad.1 + ad.2), Finset.sum_add_distrib,
      show levelSixCuspWidth 0 = 1 by decide, widthOne_sum_swap hn, levelSixUnitPhaseCount]
    simp [two_mul]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one]
  rw [h₀, hw _ (by decide), hw _ (by decide), hw _ (by decide)]
  change 2 * levelSixUnitPhaseCount n 1 + (levelSixUnitPhaseCount n 6 +
    (levelSixUnitPhaseCount n 2 + (levelSixUnitPhaseCount n 3 + 0))) = _
  omega

end NewmanParity
