module

public import NewmanParity.LevelSixUnitInfinityBlock
import all NewmanParity.LevelSixUnitDiagonal
import all NewmanParity.LevelSixDiagonalCuspExpansion
import all NewmanParity.LevelSixDiagonalCuspBlocks
import all NewmanParity.LevelSixUnitCuspPhases

/-!
# Leading term and first correction of the actual ordinary product

The target infinity chart uses complete translation blocks. Every
other target chart gives one pole per permitted phase, whose first
correction is the difference of the two actual cusp constants.
-/

public section

open Filter Function.Periodic Topology UpperHalfPlane
open scoped BigOperators

namespace NewmanParity

private theorem finite_unitBlock {n : ℕ} (hn : 0 < n) : Finite (LevelSixUnitCuspBlock n) := by
  let := finite_levelSixDeterminantCuspBlock hn
  infer_instance

@[instance_reducible] private noncomputable def blockFintype {n : ℕ} (hn : 0 < n) :
    Fintype (LevelSixUnitCuspBlock n) :=
  letI := finite_unitBlock hn
  Fintype.ofFinite _

@[instance_reducible] private noncomputable def phaseFintype {n : ℕ} (B : LevelSixUnitCuspBlock n) :
    Fintype (LevelSixUnitBlockPhase B) := Fintype.ofFinite _

instance {n : ℕ} (B : LevelSixUnitCuspBlock n) : Finite (LevelSixUnitBlockPhase B) := inferInstance

private noncomputable def blockPole {n : ℕ} (B : LevelSixUnitCuspBlock n) : ℕ :=
  if B.val.i = 0 then max B.val.a B.val.den else Nat.card (LevelSixUnitBlockPhase B)

private noncomputable def blockLeading {n : ℕ} (B : LevelSixUnitCuspBlock n) : ℂ :=
  if B.val.i = 0 then B.val.cuspLeading else 1

private theorem blockLeading_ne_zero {n : ℕ} (B : LevelSixUnitCuspBlock n) :
    blockLeading B ≠ 0 := by
  unfold blockLeading
  split_ifs
  · exact B.val.cuspLeading_ne_zero
  · exact one_ne_zero

private noncomputable def blockLinearRatio {n : ℕ} (B : LevelSixUnitCuspBlock n) : ℂ :=
  if B.val.i = 0 then
    if B.val.a + 1 = B.val.den ∨ B.val.den + 1 = B.val.a then -1 else 0
  else (Nat.card (LevelSixUnitBlockPhase B) : ℂ) * (1 / 2 - levelSixOrdinaryCuspConstant B.val.i)

/-- Exact pole exponent at infinity of the actual trace-unit diagonal product. -/
noncomputable def levelSixUnitPoleOrder {n : ℕ} (hn : 0 < n) : ℕ :=
  letI := blockFintype hn
  ∑ B : LevelSixUnitCuspBlock n, blockPole B

/-- Leading coefficient of the actual trace-unit diagonal product. -/
noncomputable def levelSixUnitLeading {n : ℕ} (hn : 0 < n) : ℂ :=
  letI := blockFintype hn
  ∏ B : LevelSixUnitCuspBlock n, blockLeading B

theorem levelSixUnitLeading_ne_zero {n : ℕ} (hn : 0 < n) : levelSixUnitLeading hn ≠ 0 := by
  unfold levelSixUnitLeading
  exact Finset.prod_ne_zero_iff.mpr fun B _ ↦ blockLeading_ne_zero B

/-- The linear coefficient after division by the leading coefficient. -/
noncomputable def levelSixUnitInfinityLinear {n : ℕ} (hn : 0 < n) : ℂ :=
  letI := blockFintype hn
  ∑ B : LevelSixUnitCuspBlock n, blockLinearRatio B

private noncomputable def rawBlock {n : ℕ} (B : LevelSixUnitCuspBlock n) (z : ℍ) : ℂ :=
  letI := phaseFintype B
  ∏ k : LevelSixUnitBlockPhase B, (levelSixOrdinaryX z -
    levelSixOrdinaryX (levelSixOrdinaryCuspChart B.val.i (B.val.point k.val z)))

private theorem levelSixUnitDeterminantProduct_eq_blocks {n : ℕ} (hn : 0 < n) (h6 : 6 ∣ n)
    (z : ℍ) :
    levelSixUnitDeterminantProduct hn z =
      letI := blockFintype hn
      ∏ B : LevelSixUnitCuspBlock n, rawBlock B z := by
  let := blockFintype hn
  let (B : LevelSixUnitCuspBlock n) := phaseFintype B
  let := finite_levelSixUnitDeterminantCoset hn
  let : Fintype (LevelSixUnitDeterminantCoset n) := Fintype.ofFinite _
  let f (Q : Σ B : LevelSixUnitCuspBlock n, LevelSixUnitBlockPhase B) :=
    levelSixOrdinaryX z -
      levelSixOrdinaryX (levelSixOrdinaryCuspChart Q.1.val.i (Q.1.val.point Q.2.val z))
  change (∏ C : LevelSixUnitDeterminantCoset n, levelSixUnitDeterminantFactor hn C z) = _
  calc
    _ = ∏ Q, f Q := (Fintype.prod_equiv (levelSixUnitCuspBlockEquiv hn h6) f
      (levelSixUnitDeterminantFactor hn · z) fun ⟨B,k⟩ ↦
        congrArg (levelSixOrdinaryX z - ·)
          (levelSixUnitDeterminantValue_eq_cuspBlock hn h6 B k z).symm).symm
    _ = _ := by rw [Fintype.prod_sigma] <;> rfl

private theorem block_a_ne_den {n : ℕ} (h6 : 6 ∣ n) (B : LevelSixUnitCuspBlock n)
    (hi : B.val.i = 0) : B.val.a ≠ B.val.den := by
  have hw : levelSixCuspWidth B.val.i = 1 := by rw [hi]; rfl
  have hd : B.val.den = B.val.d := by simp [LevelSixDeterminantCuspBlock.den, hw]
  intro he
  have had : B.val.a = B.val.d := he.trans hd
  have hp : 2 ∣ B.val.a * B.val.a := by
    rw [congrArg (B.val.a * ·) had, B.val.det_eq]
    exact (show 2 ∣ 6 by decide).trans h6
  have ha : 2 ∣ B.val.a := (Nat.prime_two.dvd_mul.mp hp).elim id id
  have hg : 2 ∣ Nat.gcd (Nat.gcd B.val.a B.val.d) 6 :=
    Nat.dvd_gcd (Nat.dvd_gcd ha (had ▸ ha)) (by decide)
  have hh : 2 ∣ 1 := (hg.trans B.property).trans (by simp [hw])
  exact (by decide : ¬ (2 ∣ 1)) hh

private noncomputable def widthOnePhaseEquiv {n : ℕ} (B : LevelSixUnitCuspBlock n)
    (hi : B.val.i = 0) : LevelSixUnitBlockPhase B ≃ Fin B.val.den :=
  { toFun := Subtype.val
    invFun := fun k ↦ ⟨k, by simp [hi, levelSixCuspWidth]⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl }

private theorem rawBlock_widthOne {n : ℕ} (B : LevelSixUnitCuspBlock n)
    (hi : B.val.i = 0) (z : ℍ) :
    rawBlock B z = ∏ k : Fin B.val.den, (levelSixOrdinaryX z - levelSixOrdinaryX (B.val.point k z)) := by
  let := phaseFintype B
  unfold rawBlock
  exact Fintype.prod_equiv (widthOnePhaseEquiv B hi) _ _ fun k ↦ by
    change levelSixOrdinaryX z -
      levelSixOrdinaryX (levelSixOrdinaryCuspChart B.val.i (B.val.point k.val z)) =
      levelSixOrdinaryX z - levelSixOrdinaryX (B.val.point k.val z)
    have he : levelSixOrdinaryCuspChart B.val.i = id := by rw [hi]; rfl
    rw [he]
    rfl

private theorem block_linearRatio_widthOne {n : ℕ} (B : LevelSixUnitCuspBlock n)
    (hi : B.val.i = 0) (hne : B.val.a ≠ B.val.den) :
    B.val.cuspLinear / blockLeading B = blockLinearRatio B := by
  rw [blockLeading, ite_eq_left hi, blockLinearRatio, ite_eq_left hi]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have he : B.val.den + 1 ≠ B.val.a := by omega
    simp only [LevelSixDeterminantCuspBlock.cuspLeading, LevelSixDeterminantCuspBlock.cuspLinear,
      hlt, he, ite_true, ite_false, or_false, div_one]
  · have he : B.val.a + 1 ≠ B.val.den := by omega
    simp only [LevelSixDeterminantCuspBlock.cuspLeading, LevelSixDeterminantCuspBlock.cuspLinear,
      not_lt_of_ge hgt.le, hgt, he, ite_true, ite_false, false_or, div_neg, div_one]
    split_ifs <;> simp

private theorem finiteFactor_jet {n : ℕ} (B : LevelSixUnitCuspBlock n)
    (hi : B.val.i ≠ 0) (k : LevelSixUnitBlockPhase B) :
    CuspJet (fun z ↦ cuspQ z * (levelSixOrdinaryX z -
      levelSixOrdinaryX (levelSixOrdinaryCuspChart B.val.i (B.val.point k.val z))))
      1 (1 / 2 - levelSixOrdinaryCuspConstant B.val.i) := by
  have hh := tendsto_levelSixOrdinaryX_sub_pole.sub
    ((tendsto_levelSixOrdinaryCuspChart B.val.i hi).comp (B.val.tendsto_point k.val))
  apply hh.congr'
  filter_upwards with z
  change (levelSixOrdinaryX z - (cuspQ z)⁻¹) - _ = _
  simp only [Function.comp_apply]
  field_simp [cuspQ_ne_zero z]
  ring

private theorem block_jet {n : ℕ} (h6 : 6 ∣ n) (B : LevelSixUnitCuspBlock n) :
    CuspJet (fun z ↦ cuspQ z ^ blockPole B * rawBlock B z / blockLeading B) 1
      (blockLinearRatio B) := by
  by_cases hi : B.val.i = 0
  · have hne := block_a_ne_den h6 B hi
    rw [← block_linearRatio_widthOne B hi hne]
    have hh := (B.val.tendsto_ordinaryWidthOneBlock_sub_leading_div hne).div_const (blockLeading B)
    apply hh.congr'
    filter_upwards with z
    rw [rawBlock_widthOne B hi z]
    have hL : B.val.cuspLeading = blockLeading B := (ite_eq_left hi).symm
    rw [← hL, blockPole, ite_eq_left hi]
    dsimp only [cuspQ]
    field_simp [B.val.cuspLeading_ne_zero, qParam_ne_zero _]
  · let := phaseFintype B
    rw [blockLinearRatio, ite_eq_right hi]
    rw [Nat.card_eq_fintype_card, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    apply (CuspJet.prod_of_leading_one Finset.univ _ _ fun k _ ↦ finiteFactor_jet B hi k).congr
    intro z
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    simp only [blockPole, blockLeading, hi, ite_false, div_one, Nat.card_eq_fintype_card, rawBlock]

/-- First jet of the original product at infinity, normalized by its
actual nonzero leading coefficient. -/
theorem tendsto_levelSixUnitProduct_normalized_sub_one_div {n : ℕ}
    (hn : 0 < n) (h6 : 6 ∣ n) :
    Tendsto (fun z : ℍ ↦ (qParam 1 (z : ℂ) ^ levelSixUnitPoleOrder hn *
      levelSixUnitDeterminantProduct hn z / levelSixUnitLeading hn - 1) / qParam 1 (z : ℂ))
      atImInfty (𝓝 (levelSixUnitInfinityLinear hn)) := by
  let := blockFintype hn
  change CuspJet _ 1 _
  apply (CuspJet.prod_of_leading_one Finset.univ _ _ fun B _ ↦ block_jet h6 B).congr
  intro z
  rw [levelSixUnitDeterminantProduct_eq_blocks hn h6 z]
  simp only [Finset.prod_div_distrib, Finset.prod_mul_distrib, levelSixUnitLeading,
    levelSixUnitPoleOrder, ← Finset.prod_pow_eq_pow_sum, cuspQ]

/-- Actual leading term at infinity, with a checked nonzero coefficient. -/
theorem tendsto_levelSixUnitProduct_normalized {n : ℕ} (hn : 0 < n) (h6 : 6 ∣ n) :
    Tendsto (fun z : ℍ ↦ qParam 1 (z : ℂ) ^ levelSixUnitPoleOrder hn *
      levelSixUnitDeterminantProduct hn z) atImInfty (𝓝 (levelSixUnitLeading hn)) := by
  have hj : CuspJet (fun z : ℍ ↦ cuspQ z ^ levelSixUnitPoleOrder hn *
      levelSixUnitDeterminantProduct hn z / levelSixUnitLeading hn) 1 (levelSixUnitInfinityLinear hn) :=
    tendsto_levelSixUnitProduct_normalized_sub_one_div hn h6
  simpa only [cuspQ, one_mul, div_mul_cancel₀ _ (levelSixUnitLeading_ne_zero hn)] using
    (hj.tendsto.mul_const (levelSixUnitLeading hn))

end NewmanParity
