import NewmanParity.CMOrdinary
import NewmanParity.CMLevelThreeEtaUniqueness
import NewmanParity.LevelTwoCycleRigidity

/-!
# Distinct CM classes remain distinct at the common place above two

In a fixed split degree-two orientation each class cycle is entirely at one
endpoint. If the chosen direction is not the unit direction, the Fricke
of the predecessor gives the reverse cycle, now on the unit branch.
Contraction then separates all distinct classical singular moduli.
-/

open NumberField UpperHalfPlane ModularGroup
open scoped MatrixGroups

namespace NewmanParity

local notation "v₂" => complexTwoValuationSubring.valuation

section Split

variable {D : ℕ} (hd : 0 < D) (hD : D % 24 = 23) (hsq : Squarefree D)
local notation "C" => ClassGroup (𝓞 (CMField D))

private theorem orientation_one :
    (1 : ZMod 12) = 1 ∨ (1 : ZMod 12) = 5 ∨ (1 : ZMod 12) = 7 ∨ (1 : ZMod 12) = 11 :=
  Or.inl rfl

include hd hD hsq

/-- The unit cycle follows the chosen degree-two class permutation, or its inverse.
The reverse direction is the Fricke image of the preceding edge. -/
theorem exists_cmClassJ_unit_cycle_with_orientation (A : C) :
    ∃ (e : Equiv.Perm C) (z : C → ℍ),
      (e = cmClassTwoStep hd hD hsq 1 orientation_one ∨
        e = (cmClassTwoStep hd hD hsq 1 orientation_one).symm) ∧
      (∀ B, modularJ (z B) = cmClassJ D B) ∧
      (∀ B, modularJ (scalePoint 2 (by decide) (z B)) = cmClassJ D (e B)) ∧
      (∀ B, v₂ (levelTwoAnalyticR (z (e B))) = v₂ (levelTwoAnalyticR (z B))) ∧
      v₂ (levelTwoAnalyticR (z A)) = 1 := by
  let e := cmClassTwoStep hd hD hsq 1 orientation_one
  let z (B : C) : ℍ := (cmClassTwoForm hd hD hsq 1 orientation_one B).point hd
  have hJ (B : C) : modularJ (z B) = cmClassJ D B :=
    cmClassTwoPeriod_modularJ hd hD hsq 1 orientation_one B
  have hJ₂ (B : C) : modularJ (scalePoint 2 (by decide) (z B)) = cmClassJ D (e B) :=
    cmClassTwoPeriod_modularJ_scaleTwo hd hD hsq 1 orientation_one B
  have hv (B : C) : v₂ (levelTwoAnalyticR (z (e B))) = v₂ (levelTwoAnalyticR (z B)) :=
    cmClassTwoPeriod_valuation_step hd hD hsq 1 orientation_one B
  rcases cmClassTwoPeriod_valuation_endpoint hd hD hsq 1 orientation_one A with ha | ha
  · exact ⟨e, z, Or.inl rfl, hJ, hJ₂, hv, ha⟩
  let w (B : C) : ℍ := levelTwoFricke (z (e.symm B))
  have hinv (B : C) : v₂ (levelTwoAnalyticR (z (e.symm B))) = v₂ (levelTwoAnalyticR (z B)) := by
    simpa only [Equiv.apply_symm_apply] using (hv (e.symm B)).symm
  have hval (B : C) : v₂ (levelTwoAnalyticR (w B)) =
      v₂ (4096 : ℂ) / v₂ (levelTwoAnalyticR (z B)) := by
    dsimp only [w]
    rw [levelTwoAnalyticR_fricke, (v₂).map_div, hinv]
  refine ⟨e.symm, w, Or.inr rfl, ?_, ?_, ?_, ?_⟩
  · intro B
    dsimp only [w]
    rw [levelTwoFricke, modularJ_smul, hJ₂, Equiv.apply_symm_apply]
  · intro B
    dsimp only [w]
    rw [scalePoint_levelTwoFricke, modularJ_smul, hJ]
  · intro B
    rw [hval, hval, hinv]
  · change v₂ (levelTwoAnalyticR (z A)) = v₂ (4096 : ℂ) at ha
    rw [hval, ha, div_self ((v₂).pos_iff.mpr (by norm_num)).ne']

/-- Every ideal class belongs to a finite unit cycle of actual cyclic-two quotients. -/
theorem exists_cmClassJ_unit_cycle (A : C) :
    ∃ (e : Equiv.Perm C) (z : C → ℍ),
      (∀ B, modularJ (z B) = cmClassJ D B) ∧
      (∀ B, modularJ (scalePoint 2 (by decide) (z B)) = cmClassJ D (e B)) ∧
      (∀ B, v₂ (levelTwoAnalyticR (z (e B))) = v₂ (levelTwoAnalyticR (z B))) ∧
      v₂ (levelTwoAnalyticR (z A)) = 1 := by
  obtain ⟨e, z, _, hJ, hJ₂, hv, hA⟩ :=
    exists_cmClassJ_unit_cycle_with_orientation hd hD hsq A
  exact ⟨e, z, hJ, hJ₂, hv, hA⟩

/-- Distinct ideal classes give distinct reduced classical singular moduli at
the common place above two. -/
theorem cmClassJResidue_injective : Function.Injective (cmClassJResidue hD hsq) := by
  intro A B hAB
  obtain ⟨e, z, hzJ, hzJ₂, hzval, hz1⟩ := exists_cmClassJ_unit_cycle hd hD hsq A
  obtain ⟨f, w, hwJ, hwJ₂, hwval, hw1⟩ := exists_cmClassJ_unit_cycle hd hD hsq B
  let p : Equiv.Perm (C × C) := Equiv.prodCongr e f
  let zs (n : ℕ) := z (((p : C × C → C × C)^[n] (A, B)).1)
  let ws (n : ℕ) := w (((p : C × C → C × C)^[n] (A, B)).2)
  have hzunit (n : ℕ) : v₂ (levelTwoAnalyticR (zs n)) = 1 := by
    induction n with
    | zero => exact hz1
    | succ n ih =>
      dsimp only [zs]
      rw [Function.iterate_succ_apply']
      exact (hzval _).trans ih
  have hwunit (n : ℕ) : v₂ (levelTwoAnalyticR (ws n)) = 1 := by
    induction n with
    | zero => exact hw1
    | succ n ih =>
      dsimp only [ws]
      rw [Function.iterate_succ_apply']
      exact (hwval _).trans ih
  have hzstep (n : ℕ) : modularJ (zs (n + 1)) = modularJ (scalePoint 2 (by decide) (zs n)) := by
    dsimp only [zs]
    rw [Function.iterate_succ_apply']
    exact (hzJ _).trans (hzJ₂ _).symm
  have hwstep (n : ℕ) : modularJ (ws (n + 1)) = modularJ (scalePoint 2 (by decide) (ws n)) := by
    dsimp only [ws]
    rw [Function.iterate_succ_apply']
    exact (hwJ _).trans (hwJ₂ _).symm
  have hperiod : (p : C × C → C × C)^[orderOf p] (A, B) = (A, B) := by
    rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one]
    rfl
  have hzret : modularJ (zs (orderOf p)) = modularJ (zs 0) := by
    simp only [zs, hperiod, Function.iterate_zero, id_eq]
  have hwret : modularJ (ws (orderOf p)) = modularJ (ws 0) := by
    simp only [ws, hperiod, Function.iterate_zero, id_eq]
  have hclose : v₂ (modularJ (zs 0) - modularJ (ws 0)) < 1 := by
    change v₂ (modularJ (z A) - modularJ (w B)) < 1
    rw [hzJ, hwJ]
    let a : integralClosure ℤ ℂ := ⟨cmClassJ D A, cmClassJ_isIntegral D hD hsq A⟩
    let b : integralClosure ℤ ℂ := ⟨cmClassJ D B, cmClassJ_isIntegral D hD hsq B⟩
    change complexTwoResidueMap a = complexTwoResidueMap b at hAB
    change v₂ ((a : ℂ) - (b : ℂ)) < 1
    exact (complexTwoResidueMap_eq_iff_sub_valuation_lt_one a b).mp hAB
  apply cmClassJ_injective D
  refine (hzJ A).symm.trans ((modularJ_eq_of_unit_levelTwo_cycles zs ws (orderOf_pos p)
    hzunit hwunit hzstep hwstep hzret hwret hclose).trans (hwJ B))

end Split

end NewmanParity
