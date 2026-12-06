module

public import NewmanParity.LevelSixUnitCuspCharts
import all NewmanParity.LevelSixUnitDiagonal
import all NewmanParity.LevelSixUnitDeterminants
import all NewmanParity.LevelSixDiagonalInvariance
import all NewmanParity.LevelSixOrdinaryEta
import all NewmanParity.LevelSixCuspRepresentatives
import Mathlib.Tactic.FieldSimp

/-!
# Möbius transport of the ordinary determinant product

At each finite cusp the ordinary eta coordinate is a fractional-linear
transform of itself. The genuine trace-unit cosets are permuted under
integral right multiplication and under Atkin–Lehner transport.
-/

public section

open Matrix ModularGroup UpperHalfPlane
open scoped MatrixGroups BigOperators

namespace NewmanParity

/-- The ordinary coordinate never equals any of its three finite cusp values in `ℍ`. -/
theorem levelSixOrdinaryX_sub_cuspConstant_ne_zero (i : Fin 4) (hi : i ≠ 0) (z : ℍ) :
    levelSixOrdinaryX z - levelSixOrdinaryCuspConstant i ≠ 0 := by
  have h₀ := levelSixOrdinaryEta_ne_zero z
  have h₁ := sub_ne_zero.mpr (levelSixOrdinaryEta_ne_one z)
  have h₉ : levelSixOrdinaryEta z - 9 ≠ 0 := by
    intro hz
    apply ordinaryEtaTwo_ne_zero z
    rw [ordinaryEtaTwo_eq_ratio, hz, zero_div]
  fin_cases i
  · exact (hi rfl).elim
  · convert h₉ using 1
    norm_num [levelSixOrdinaryX, levelSixOrdinaryCuspConstant]
    ring
  · convert h₁ using 1
    norm_num [levelSixOrdinaryX, levelSixOrdinaryCuspConstant]
    ring
  · convert h₀ using 1
    norm_num [levelSixOrdinaryX, levelSixOrdinaryCuspConstant]

/-- Outside the pole cusp the exact ordinary chart is the indicated Möbius transform. -/
theorem levelSixOrdinaryX_ordinaryCuspChart_eq (i : Fin 4) (hi : i ≠ 0) (z : ℍ) :
    levelSixOrdinaryX (levelSixOrdinaryCuspChart i z) =
      levelSixOrdinaryCuspConstant i + levelSixOrdinaryCuspSlope i /
        (levelSixOrdinaryX z - levelSixOrdinaryCuspConstant i) := by
  have h := levelSixOrdinaryX_sub_cuspConstant_ne_zero i hi z
  fin_cases i
  · exact (hi rfl).elim
  · change levelSixOrdinaryEta (levelSixFricke z) - 7 / 2 =
      11 / 2 + 72 / (levelSixOrdinaryEta z - 7 / 2 - 11 / 2)
    rw [levelSixOrdinaryEta_fricke]
    have h₉ : levelSixOrdinaryEta z - 9 ≠ 0 := by
      convert h using 1
      change _ = levelSixOrdinaryEta z - 7 / 2 - 11 / 2
      ring
    rw [show levelSixOrdinaryEta z - 7 / 2 - 11 / 2 =
      levelSixOrdinaryEta z - 9 by ring]
    field_simp [h₉]
    ring
  · change levelSixOrdinaryEta (levelSixAtkinLehnerTwo z) - 7 / 2 =
      -5 / 2 + (-8) / (levelSixOrdinaryEta z - 7 / 2 - (-5 / 2))
    rw [levelSixOrdinaryEta_atkinTwo, show levelSixOrdinaryEta z - 7 / 2 - (-5 / 2) =
      levelSixOrdinaryEta z - 1 by ring]
    field_simp [sub_ne_zero.mpr (levelSixOrdinaryEta_ne_one z)]
    ring
  · change levelSixOrdinaryEta (levelSixAtkinLehnerThree z) - 7 / 2 =
      -7 / 2 + 9 / (levelSixOrdinaryEta z - 7 / 2 - (-7 / 2))
    rw [levelSixOrdinaryEta_atkinThree,
      show levelSixOrdinaryEta z - 7 / 2 - (-7 / 2) = levelSixOrdinaryEta z by ring]
    ring

private theorem levelSixOrdinaryX_gammaRight (g : CongruenceSubgroup.Gamma0 6) (z : ℍ) :
    levelSixOrdinaryX (g.val • z) = levelSixOrdinaryX z := by
  simp only [levelSixOrdinaryX, levelSixOrdinaryEta_smul _
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (CongruenceSubgroup.Gamma0_mem.mp g.property))]

private theorem levelSixUnitDeterminantValue_gammaRight {n : ℕ} (hn : 0 < n)
    (g : CongruenceSubgroup.Gamma0 6) (C : LevelSixUnitDeterminantCoset n) (z : ℍ) :
    levelSixUnitDeterminantValue hn C (g.val • z) =
      levelSixUnitDeterminantValue hn (levelSixUnitDeterminantGammaRightEquiv g C) z := by
  obtain ⟨c, hc⟩ := C
  revert hc
  refine Quotient.inductionOn c (fun M hM ↦ ?_)
  change levelSixOrdinaryX (M.realMatrix hn • (g.val • z)) =
    levelSixOrdinaryX ((gammaRightMultiply g M).realMatrix hn • z)
  rw [gammaRightMultiply_realMatrix_smul]

/-- The actual trace-unit product is invariant under the ordinary group. -/
theorem levelSixUnitDeterminantProduct_gamma0 {n : ℕ} (hn : 0 < n)
    (g : CongruenceSubgroup.Gamma0 6) (z : ℍ) :
    levelSixUnitDeterminantProduct hn (g.val • z) = levelSixUnitDeterminantProduct hn z := by
  classical
  let := finite_levelSixUnitDeterminantCoset hn
  let : Fintype (LevelSixUnitDeterminantCoset n) := Fintype.ofFinite _
  unfold levelSixUnitDeterminantProduct
  change (∏ C : LevelSixUnitDeterminantCoset n, _) = ∏ C : LevelSixUnitDeterminantCoset n, _
  simp only [levelSixUnitDeterminantFactor, levelSixOrdinaryX_gammaRight,
    levelSixUnitDeterminantValue_gammaRight]
  exact Fintype.prod_equiv (levelSixUnitDeterminantGammaRightEquiv g) _ _ fun _ ↦ rfl

private noncomputable def cuspMobius (i : Fin 4) (x : ℂ) : ℂ :=
  levelSixOrdinaryCuspConstant i + levelSixOrdinaryCuspSlope i /
    (x - levelSixOrdinaryCuspConstant i)

private def generatorChart (p : Bool) : Fin 4 := if p then 3 else 2

private theorem generatorChart_apply (p : Bool) (z : ℍ) :
    levelSixOrdinaryCuspChart (generatorChart p) z = levelSixAtkinPerm p z := by
  cases p
  · exact (levelSixAtkinPerm_false_apply z).symm
  · exact (levelSixAtkinPerm_true_apply z).symm

private theorem value_atkin {n : ℕ} (hn : 0 < n) (p : Bool)
    (C : LevelSixUnitDeterminantCoset n) (z : ℍ) :
    levelSixUnitDeterminantValue hn C (levelSixAtkinPerm p z) = cuspMobius (generatorChart p)
      (levelSixUnitDeterminantValue hn (levelSixUnitDeterminantAtkinEquiv p C) z) := by
  obtain ⟨c, hc⟩ := C
  revert hc
  refine Quotient.inductionOn c (fun M hM ↦ ?_)
  change levelSixOrdinaryX (M.realMatrix hn • levelSixAtkinPerm p z) = cuspMobius (generatorChart p)
    (levelSixOrdinaryX ((M.atkinConj p).realMatrix hn • z))
  rw [atkinConj_act hn p M z, ← generatorChart_apply]
  apply levelSixOrdinaryX_ordinaryCuspChart_eq
  cases p <;> decide

/-- Exact right-coset permutation accompanying the ordinary Möbius transport. -/
private theorem exists_cuspMobius_equiv {n : ℕ} (hn : 0 < n) (i : Fin 4) (hi : i ≠ 0) :
    ∃ e : LevelSixUnitDeterminantCoset n ≃ LevelSixUnitDeterminantCoset n,
      ∀ C z, levelSixUnitDeterminantValue hn C (levelSixOrdinaryCuspChart i z) =
        cuspMobius i (levelSixUnitDeterminantValue hn (e C) z) := by
  fin_cases i
  · exact (hi rfl).elim
  · let g : CongruenceSubgroup.Gamma0 6 := gammaSixOfDvd T (by simp)
    refine ⟨(levelSixUnitDeterminantAtkinEquiv false).trans
      ((levelSixUnitDeterminantAtkinEquiv true).trans (levelSixUnitDeterminantGammaRightEquiv g)),
      fun C z ↦ ?_⟩
    change levelSixUnitDeterminantValue hn C (levelSixFricke z) = _
    have hg (w : ℍ) : levelSixOrdinaryX (T • w) = levelSixOrdinaryX w :=
      levelSixOrdinaryX_gammaRight g w
    rw [levelSixFricke_eq_atkinLehner_comp, ← levelSixAtkinPerm_false_apply,
      ← levelSixAtkinPerm_true_apply, value_atkin, value_atkin,
      show T • z = g.val • z from rfl, levelSixUnitDeterminantValue_gammaRight]
    rw [Equiv.trans_apply, Equiv.trans_apply, levelSixUnitDeterminantValue_out]
    set w := (Quotient.out (levelSixUnitDeterminantGammaRightEquiv g
      (levelSixUnitDeterminantAtkinEquiv true
        (levelSixUnitDeterminantAtkinEquiv false C))).val).realMatrix hn • z
    have hf := levelSixOrdinaryX_ordinaryCuspChart_eq 1 (by decide) w
    change levelSixOrdinaryX (levelSixFricke w) = cuspMobius 1 (levelSixOrdinaryX w) at hf
    rw [levelSixFricke_eq_atkinLehner_comp] at hf
    change levelSixOrdinaryX (levelSixOrdinaryCuspChart 2
      (levelSixOrdinaryCuspChart 3 (T • w))) = _ at hf
    rw [levelSixOrdinaryX_ordinaryCuspChart_eq 2 (by decide),
      levelSixOrdinaryX_ordinaryCuspChart_eq 3 (by decide), hg] at hf
    exact hf
  · refine ⟨levelSixUnitDeterminantAtkinEquiv false, fun C z ↦ ?_⟩
    exact congrArg (levelSixUnitDeterminantValue hn C) (generatorChart_apply false z) |>.trans
      (value_atkin hn false C z)
  · refine ⟨levelSixUnitDeterminantAtkinEquiv true, fun C z ↦ ?_⟩
    exact congrArg (levelSixUnitDeterminantValue hn C) (generatorChart_apply true z) |>.trans
      (value_atkin hn true C z)

/-- The Möbius transport identity for the actual trace-unit product at each finite cusp. -/
theorem levelSixUnitDeterminantProduct_ordinaryCuspChart_eq {n : ℕ} (hn : 0 < n)
    (i : Fin 4) (hi : i ≠ 0) (z : ℍ) :
    letI := finite_levelSixUnitDeterminantCoset hn
    letI : Fintype (LevelSixUnitDeterminantCoset n) := Fintype.ofFinite _
    levelSixUnitDeterminantProduct hn (levelSixOrdinaryCuspChart i z) =
      (-levelSixOrdinaryCuspSlope i) ^ Nat.card (LevelSixUnitDeterminantCoset n) *
        levelSixUnitDeterminantProduct hn z /
        ((levelSixOrdinaryX z - levelSixOrdinaryCuspConstant i) ^
          Nat.card (LevelSixUnitDeterminantCoset n) *
          ∏ C : LevelSixUnitDeterminantCoset n,
            (levelSixUnitDeterminantValue hn C z - levelSixOrdinaryCuspConstant i)) := by
  classical
  let := finite_levelSixUnitDeterminantCoset hn
  let : Fintype (LevelSixUnitDeterminantCoset n) := Fintype.ofFinite _
  let S := LevelSixUnitDeterminantCoset n
  let c := levelSixOrdinaryCuspConstant i
  let k := levelSixOrdinaryCuspSlope i
  let x := levelSixOrdinaryX z
  let y (C : S) := levelSixUnitDeterminantValue hn C z
  obtain ⟨e, he⟩ := exists_cuspMobius_equiv hn i hi
  have hf (C : S) : levelSixUnitDeterminantFactor hn C (levelSixOrdinaryCuspChart i z) =
      ((-k) * (x - y (e C))) / ((x - c) * (y (e C) - c)) := by
    rw [levelSixUnitDeterminantFactor, levelSixOrdinaryX_ordinaryCuspChart_eq i hi, he]
    change (c + k / (x - c)) - (c + k / (y (e C) - c)) = _
    have hx : x - c ≠ 0 := levelSixOrdinaryX_sub_cuspConstant_ne_zero i hi z
    have hy : y (e C) - c ≠ 0 := by
      dsimp only [y]
      rw [levelSixUnitDeterminantValue_out]
      apply levelSixOrdinaryX_sub_cuspConstant_ne_zero i hi
    field_simp [hx, hy]
    ring
  change (∏ C : S, _) = _
  simp only [hf]
  rw [Fintype.prod_equiv e _ (fun C ↦ (-k * (x - y C)) / ((x - c) * (y C - c)))
    (fun _ ↦ rfl), Finset.prod_div_distrib, Finset.prod_mul_distrib,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card]
  rfl

end NewmanParity
