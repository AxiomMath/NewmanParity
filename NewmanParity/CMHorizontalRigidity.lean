import NewmanParity.CMResidueSeparability
import NewmanParity.LevelSixUnitBranch
import NewmanParity.LevelThreeMarkTransport

/-!
# An ordinary residue target determines the target of a marked CM period

The four markings travel bijectively along a finite cycle of actual double
quotients. Their triple quotients form unit cycles as well. Two such
trajectories with the same initial residue must coincide at the level of
their classical invariants by strict contraction.
-/

open NumberField UpperHalfPlane
open scoped MatrixGroups

namespace NewmanParity

local notation "v₂" => complexTwoValuationSubring.valuation

/-- If an actual degree-three quotient of an oriented CM period has the
residue of a maximal-order CM target, its characteristic-zero invariant
equals that singular modulus. -/
theorem modularJ_scaleThree_eq_cmClassJ_of_close {D : ℕ}
    (hd : 0 < D) (hD : D % 24 = 23) (hsq : Squarefree D)
    (A B : ClassGroup (𝓞 (CMField D))) (u : ℍ) (hu : modularJ u = cmClassJ D A)
    (hclose : v₂ (modularJ (scalePoint 3 (by decide) u) - cmClassJ D B) < 1) :
    modularJ (scalePoint 3 (by decide) u) = cmClassJ D B := by
  let C := ClassGroup (𝓞 (CMField D))
  obtain ⟨e, z, hzJ, hzJ₂, hzval, hz1⟩ := exists_cmClassJ_unit_cycle hd hD hsq A
  obtain ⟨f, w, hwJ, hwJ₂, hwval, hw1⟩ := exists_cmClassJ_unit_cycle hd hD hsq B
  have he (L : C) : ∃ g : SL(2, ℤ), g • scalePoint 2 (by decide) (z L) = z (e L) :=
    (modularJ_eq_iff_exists_sl_smul _ _).mp ((hzJ₂ L).trans (hzJ (e L)).symm)
  choose g hg using he
  obtain ⟨a, ha⟩ := (modularJ_eq_iff_exists_sl_smul (z A) u).mp ((hzJ A).trans hu.symm)
  have ht : levelThreeAnalyticT u =
      levelThreeAnalyticT (levelThreeMarkedPeriod (z A) (levelThreeMark a)) := by
    rw [← ha]
    exact levelThreeAnalyticT_smul_eq_markedPeriod _ _
  let M := Σ _ : C, Fin 4
  let m : Equiv.Perm M := Equiv.sigmaCongr e (fun L ↦ levelThreeMarkStep (g L))
  let p : Equiv.Perm (M × C) := Equiv.prodCongr m f
  let s : M × C := (⟨A, levelThreeMark a⟩, B)
  let pt (n : ℕ) := (p : M × C → M × C)^[n] s
  let zm (n : ℕ) := levelThreeMarkedPeriod (z (pt n).1.1) (pt n).1.2
  let zs (n : ℕ) := scalePoint 3 (by decide) (zm n)
  let ws (n : ℕ) := w (pt n).2
  have hzunit' (n : ℕ) : v₂ (levelTwoAnalyticR (z (pt n).1.1)) = 1 := by
    induction n with
    | zero => exact hz1
    | succ n ih =>
      dsimp only [pt]
      rw [Function.iterate_succ_apply']
      exact (hzval _).trans ih
  have hzunit (n : ℕ) : v₂ (levelTwoAnalyticR (zs n)) = 1 := by
    dsimp only [zs]
    rw [levelTwoAnalyticR_valuation_scaleThree]
    · dsimp only [zm]
      rw [levelTwoAnalyticR_levelThreeMarkedPeriod]
      exact hzunit' n
    · dsimp only [zm]
      rw [modularJ_levelThreeMarkedPeriod, hzJ]
      exact cmClassJ_isIntegral D hD hsq _
    · dsimp only [zm]
      rw [modularJ_scaleTwo_levelThreeMarkedPeriod, hzJ₂]
      exact cmClassJ_isIntegral D hD hsq _
  have hwunit (n : ℕ) : v₂ (levelTwoAnalyticR (ws n)) = 1 := by
    induction n with
    | zero => exact hw1
    | succ n ih =>
      dsimp only [ws, pt]
      rw [Function.iterate_succ_apply']
      exact (hwval _).trans ih
  have hzstep (n : ℕ) :
      modularJ (zs (n + 1)) = modularJ (scalePoint 2 (by decide) (zs n)) := by
    dsimp only [zs, zm, pt]
    rw [Function.iterate_succ_apply']
    exact modularJ_scaleThree_mark_step (hg _) _
  have hwstep (n : ℕ) :
      modularJ (ws (n + 1)) = modularJ (scalePoint 2 (by decide) (ws n)) := by
    dsimp only [ws, pt]
    rw [Function.iterate_succ_apply']
    exact (hwJ _).trans (hwJ₂ _).symm
  have hp : (p : M × C → M × C)^[orderOf p] s = s := by
    rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one]
    rfl
  have hzret : modularJ (zs (orderOf p)) = modularJ (zs 0) := by
    simp only [zs, zm, pt, hp, Function.iterate_zero, id_eq]
  have hwret : modularJ (ws (orderOf p)) = modularJ (ws 0) := by
    simp only [ws, pt, hp, Function.iterate_zero, id_eq]
  have hzu : modularJ (zs 0) = modularJ (scalePoint 3 (by decide) u) := by
    change modularJ (scalePoint 3 (by decide)
      (levelThreeMarkedPeriod (z A) (levelThreeMark a))) = _
    rw [modularJ_scaleThree_eq_levelThreeTargetJ, modularJ_scaleThree_eq_levelThreeTargetJ, ht]
  have hwu : modularJ (ws 0) = cmClassJ D B := hwJ B
  have hclose' : v₂ (modularJ (zs 0) - modularJ (ws 0)) < 1 := by
    rwa [hzu, hwu]
  exact hzu.symm.trans ((modularJ_eq_of_unit_levelTwo_cycles zs ws (orderOf_pos p)
    hzunit hwunit hzstep hwstep hzret hwret hclose').trans hwu)

end NewmanParity
