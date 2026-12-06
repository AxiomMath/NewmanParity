module

public import NewmanParity.JacobiSplitCuspArithmetic
public import NewmanParity.LZJacobiSplitWindow
public import NewmanParity.PartitionSeries
import NewmanParity.JacobiCuspResidue
import NewmanParity.CosetSlashSturm
import NewmanParity.Level576Index
import NewmanParity.LevelOneIntegral

/-!
# The split Jacobi congruence

Compare the odd-cleared fourth power to the level-one form `E₄²`. The
weight-eight bound at level 576 is at most 768. Frobenius in characteristic
two leaves only degrees divisible by 96, so the verified nine ordinary
coefficients suffice. This is a congruence for a split Jacobi component,
not an identification of its coefficients with CM orbit traces.
-/

public section

namespace NewmanParity

open UpperHalfPlane ModularForm PowerSeries Matrix.SpecialLinearGroup
open scoped MatrixGroups ModularForm ENat

private abbrev Γ := CongruenceSubgroup.Gamma0 576

private noncomputable def E4Sq : ModularForm 𝒮ℒ 8 :=
  ModularForm.mcast (by norm_num) (ModularForm.E₄.pow 2)

private noncomputable def E4SqAtLevel : ModularForm Γ 8 where
  toFun := E4Sq
  slash_action_eq' _ := by
    rintro ⟨g, _, rfl⟩
    exact SlashInvariantForm.slash_action_eqn E4Sq.toSlashInvariantForm _ ⟨g, rfl⟩
  holo' := E4Sq.holo'
  bdd_at_cusps' hc := by
    apply E4Sq.bdd_at_cusps'
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc ⊢
    exact hc

private theorem cosetSlash_E4Sq (q : SL(2, ℤ) ⧸ Γ) :
    cosetSlash Γ E4SqAtLevel q = E4Sq := by
  induction q using QuotientGroup.induction_on with | _ g =>
  rw [cosetSlash_mk, SL_slash]
  exact SlashInvariantForm.slash_action_eqn E4Sq.toSlashInvariantForm _ ⟨g⁻¹, rfl⟩

private theorem map_E4Sq_complex :
    PowerSeries.map (Int.castRingHom ℂ) (E4SeriesInt ^ 2) = qExpansion 1 E4Sq := by
  rw [map_pow, map_E4SeriesInt_complex, E4Sq, ModularForm.qExpansion_mcast,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]

private noncomputable def comparison : ModularForm Γ 8 :=
  splitJacobiOddClearedFourthForm - E4SqAtLevel

private noncomputable def comparisonSeries : PowerSeries ℤ :=
  splitJacobiOddClearedFourthSeries - E4SeriesInt ^ 2

private theorem period_one : (1 : ℝ) ∈
    ((Γ : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  rw [show Γ = CongruenceSubgroup.Gamma0 576 from rfl, CongruenceSubgroup.strictPeriods_Gamma0]
  exact AddSubgroup.mem_zmultiples _

private theorem map_comparison_complex :
    PowerSeries.map (Int.castRingHom ℂ) comparisonSeries = qExpansion 1 comparison := by
  rw [comparisonSeries, map_sub, map_splitJacobiOddClearedFourthSeries, map_E4Sq_complex]
  change qExpansion 1 splitJacobiOddClearedFourthForm - qExpansion 1 E4SqAtLevel =
    qExpansion 1 ((splitJacobiOddClearedFourthForm : ℍ → ℂ) - E4SqAtLevel)
  exact (ModularForm.qExpansion_sub one_pos period_one
    splitJacobiOddClearedFourthForm E4SqAtLevel).symm

private theorem map_intSeries {A R : Type*} [CommRing A] [CommRing R] (c : A →+* R)
    (F : PowerSeries ℤ) :
    PowerSeries.map c (PowerSeries.map (Int.castRingHom A) F) =
      PowerSeries.map (Int.castRingHom R) F := by
  rw [← RingHom.comp_apply, ← PowerSeries.map_comp, (c.comp (Int.castRingHom A)).eq_intCast']

private theorem cosetSlash_comparison (q : SL(2, ℤ) ⧸ Γ) :
    cosetSlash Γ comparison q = cosetSlash Γ splitJacobiOddClearedFourthForm q -
      cosetSlash Γ E4SqAtLevel q := by
  induction q using QuotientGroup.induction_on with | _ g =>
  simp only [cosetSlash_mk, comparison, FunLike.coe_sub, SlashAction.sub_slash]

open SplitCuspResidue in
private theorem comparison_cuspLift (q : SL(2, ℤ) ⧸ Γ) :
    ∃ b : ℂ, b ≠ 0 ∧ ∃ P : PowerSeries SplitCuspResidue.A,
      PowerSeries.map embed P = b • qExpansion 576 (cosetSlash Γ comparison q) := by
  obtain ⟨b, hb, P, hP⟩ := exists_splitJacobiOddClearedCuspLift embed phase embed_phase q
  let D := (PowerSeries.map (Int.castRingHom A) (E4SeriesInt ^ 2)).expand 576 (by decide)
  have hD : PowerSeries.map embed D = qExpansion 576 E4Sq := by
    dsimp only [D]
    rw [PowerSeries.map_expand, map_intSeries, map_E4Sq_complex,
      ← qExpansion_nat_eq_expand one_mem_strictPeriods_SL E4Sq 576 (by decide)]
    simp only [Nat.cast_ofNat]
  refine ⟨(b : ℂ), by exact_mod_cast hb.ne', P - C (b : A) * D, ?_⟩
  rw [map_sub, map_mul, PowerSeries.map_C, map_natCast, hP, hD,
    ← PowerSeries.smul_eq_C_mul, ← smul_sub, cosetSlash_comparison]
  let _ := CongruenceSubgroup.Gamma_normal 576
  let F := cosetSlashAsForm (CongruenceSubgroup.Gamma_le_Gamma0 576)
    splitJacobiOddClearedFourthForm q
  let E := cosetSlashAsForm (CongruenceSubgroup.Gamma_le_Gamma0 576) E4SqAtLevel q
  have hper : (576 : ℝ) ∈
      (CongruenceSubgroup.Gamma 576 : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
    rw [CongruenceSubgroup.strictPeriods_Gamma]
    exact AddSubgroup.mem_zmultiples _
  apply congrArg (fun T : PowerSeries ℂ ↦ (b : ℂ) • T)
  have hE : (E : ℍ → ℂ) = E4Sq := cosetSlash_E4Sq q
  rw [← hE]
  exact (ModularForm.qExpansion_sub (by norm_num : (0 : ℝ) < 576) hper F E).symm

private theorem square_expand (P : PowerSeries (ZMod 2)) : P ^ 2 = P.expand 2 (by decide) := by
  have hf : frobenius (ZMod 2) 2 = RingHom.id _ := by
    ext a
    exact (by decide : ∀ a : ZMod 2, a ^ 2 = a) a
  rw [← PowerSeries.map_frobenius_expand 2 (by decide), hf]
  exact (congrFun PowerSeries.map_id _).symm

private noncomputable abbrev binarySplit : PowerSeries (ZMod 2) :=
  PowerSeries.map (Int.castRingHom (ZMod 2)) splitJacobiOddClearedSeries

private theorem binaryFourth_eq_expand :
    PowerSeries.map (Int.castRingHom (ZMod 2)) splitJacobiOddClearedFourthSeries =
      ((binarySplit.expand 24 (by decide)).expand 2 (by decide)).expand 2 (by decide) := by
  unfold splitJacobiOddClearedFourthSeries
  rw [map_pow, PowerSeries.map_expand,
    show (4 : ℕ) = 2 * 2 by decide, pow_mul, square_expand, square_expand]

private theorem binaryFourth_coeff (m : ℕ) (hm : m ≤ 768) :
    (PowerSeries.map (Int.castRingHom (ZMod 2)) splitJacobiOddClearedFourthSeries).coeff m =
      (1 : PowerSeries (ZMod 2)).coeff m := by
  rw [binaryFourth_eq_expand]
  by_cases h₀ : m = 0
  · subst m
    simp only [coeff_expand, dvd_zero, Nat.zero_div, ite_true, coeff_one]
    exact coeff_splitJacobiOddClearedSeries 0 (by decide)
  · simp only [coeff_expand, coeff_one, h₀, ite_false]
    split_ifs with h₁ h₂ h₃
    · rw [coeff_splitJacobiOddClearedSeries _ (by omega)]
      simp only [show m / 2 / 2 / 24 ≠ 0 by omega, ite_false]
    all_goals rfl

private theorem binaryComparison_coeff (m : ℕ) (hm : m ≤ 768) :
    (PowerSeries.map (Int.castRingHom (ZMod 2)) comparisonSeries).coeff m = 0 := by
  rw [comparisonSeries, map_sub, map_pow, map_E4SeriesInt_modTwo, one_pow,
    map_sub, binaryFourth_coeff m hm, sub_self]

private theorem comparison_reduces_to_zero :
    PowerSeries.map (Int.castRingHom (ZMod 2)) comparisonSeries = 0 := by
  let A := SplitCuspResidue.A
  let c := SplitCuspResidue.embed
  let ρ := SplitCuspResidue.reduce
  let ι := SplitCuspResidue.fromBinary
  let F := PowerSeries.map (Int.castRingHom A) comparisonSeries
  have hcF : PowerSeries.map c F = qExpansion 1 comparison := by
    dsimp only [F]
    rw [map_intSeries, map_comparison_complex]
  have hred : PowerSeries.map ρ F =
      PowerSeries.map ι (PowerSeries.map (Int.castRingHom (ZMod 2)) comparisonSeries) := by
    dsimp only [F]
    rw [← RingHom.comp_apply, ← PowerSeries.map_comp,
      SplitCuspResidue.reduce_comp_int, PowerSeries.map_comp, RingHom.comp_apply]
  have hlower : (769 : ℕ∞) ≤ (PowerSeries.map ρ F).order := by
    apply PowerSeries.le_order
    intro m hm
    have hm' : m < 769 := by exact_mod_cast hm
    rw [hred, PowerSeries.coeff_map, binaryComparison_coeff m (by omega), map_zero]
  have hindex : Γ.index ≤ 1152 := gamma0_index_fiveSeventySix_le
  have hlt : (↑((8 * Γ.index) / 12) : ℕ∞) < 769 := by
    change (↑((8 * Γ.index) / 12) : ℕ∞) < ((769 : ℕ) : ℕ∞)
    exact_mod_cast (show (8 * Γ.index) / 12 < 769 by omega)
  have hz := sturm_bound_reduction_Gamma0_of_bounded_denominators c SplitCuspResidue.embed_injective
    ρ 576 (k := 8) comparison F hcF comparison_cuspLift (hlt.trans_le hlower)
  apply PowerSeries.map_injective ι ι.injective
  rw [← hred, hz, map_zero]

/-- The actual odd-cleared split Jacobi series times the Euler factor of eta
is identically `1` modulo two. The series uses ordinary degree `n` for split
Jacobi discriminant `24n−1`. -/
theorem map_splitJacobiOddClearedSeries_modTwo :
    PowerSeries.map (Int.castRingHom (ZMod 2)) splitJacobiOddClearedSeries = 1 := by
  have h := comparison_reduces_to_zero
  rw [comparisonSeries, map_sub, map_pow, map_E4SeriesInt_modTwo, one_pow, sub_eq_zero,
    binaryFourth_eq_expand] at h
  ext n
  have hn := congrArg (PowerSeries.coeff (2 * (2 * (24 * n)))) h
  rw [coeff_expand_mul, coeff_expand_mul, coeff_expand_mul] at hn
  simpa [coeff_one] using hn

/-- The actual split Jacobi coefficient, cleared by the fixed odd factor
`3^6`, has the parity of the cardinality-defined partition number. The
index `n` corresponds to the Jacobi discriminant `24n−1`.
This assertion does not identify that coefficient with a normalized CM trace. -/
theorem zagierJacobiSixOddClearedCoeff_modEq_partitionNumber (n : ℕ) :
    zagierJacobiSixOddClearedCoeff n 1 ≡ (partitionNumber n : ℤ) [ZMOD 2] := by
  let P : PowerSeries (ZMod 2) := PowerSeries.map (Int.castRingHom (ZMod 2))
    (PowerSeries.mk fun n ↦ zagierJacobiSixOddClearedCoeff n 1)
  let Q := partitionSeries (ZMod 2)
  have hPQ : etaProduct (ZMod 2) * P = 1 := by
    simpa only [P, splitJacobiOddClearedSeries, map_mul, map_etaProduct] using
      map_splitJacobiOddClearedSeries_modTwo
  have hQ : etaProduct (ZMod 2) * Q = 1 := pentagonalSeries_mul_partitionSeries _
  have he : P = Q := by
    calc
      P = P * (etaProduct (ZMod 2) * Q) := by rw [hQ, mul_one]
      _ = (etaProduct (ZMod 2) * P) * Q := by ac_rfl
      _ = Q := by rw [hPQ, one_mul]
  apply (ZMod.intCast_eq_intCast_iff _ _ 2).mp
  have hc := congrArg (PowerSeries.coeff n) he
  simp only [P, Q, coeff_map, coeff_mk, coeff_partitionSeries] at hc
  change (Int.castRingHom (ZMod 2)) (zagierJacobiSixOddClearedCoeff n 1) = _
  simpa only [Int.cast_natCast] using hc

end NewmanParity
