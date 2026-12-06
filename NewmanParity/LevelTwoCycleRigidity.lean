import NewmanParity.LevelTwoValuation

/-!
# Uniqueness on the periodic unit branch

When two periodic chains of actual degree-two quotients have unit eta
coordinates, congruence of their initial `j` values forces equality. Strict
contraction and the common period suffice; no completeness hypothesis on
complex numbers for the chosen valuation is used.
-/

open UpperHalfPlane

namespace NewmanParity

local notation "v₂" => complexTwoValuationSubring.valuation

private theorem modularJ_scaleTwo_eq_of_modularJ_eq_of_units {z w : ℍ}
    (hz : v₂ (levelTwoAnalyticR z) = 1) (hw : v₂ (levelTwoAnalyticR w) = 1)
    (h : modularJ z = modularJ w) :
    modularJ (scalePoint 2 (by decide) z) = modularJ (scalePoint 2 (by decide) w) := by
  have he := levelTwoSourceJ_sub_valuation hz hw
  rw [← modularJ_eq_levelTwoSourceJ, ← modularJ_eq_levelTwoSourceJ, h, sub_self, map_zero] at he
  have hr : levelTwoAnalyticR z = levelTwoAnalyticR w := by
    by_contra! hne
    exact (ne_of_gt ((v₂).pos_iff.mpr (sub_ne_zero.mpr hne))) he.symm
  rw [modularJ_scaleTwo_eq_levelTwoTargetJ, modularJ_scaleTwo_eq_levelTwoTargetJ, hr]

private theorem modularJ_scaleTwo_sub_valuation_lt {z w : ℍ}
    (hz : v₂ (levelTwoAnalyticR z) = 1) (hw : v₂ (levelTwoAnalyticR w) = 1)
    (hn : modularJ z ≠ modularJ w) (h : v₂ (modularJ z - modularJ w) < 1) :
    v₂ (modularJ (scalePoint 2 (by decide) z) - modularJ (scalePoint 2 (by decide) w)) <
      v₂ (modularJ z - modularJ w) := by
  have he := levelTwoSourceJ_sub_valuation hz hw
  rw [← modularJ_eq_levelTwoSourceJ, ← modularJ_eq_levelTwoSourceJ] at he
  have hneq : levelTwoAnalyticR z ≠ levelTwoAnalyticR w := by
    intro hh
    apply hn
    rw [modularJ_eq_levelTwoSourceJ z, modularJ_eq_levelTwoSourceJ w, hh]
  rw [modularJ_scaleTwo_eq_levelTwoTargetJ, modularJ_scaleTwo_eq_levelTwoTargetJ, he]
  exact levelTwoTargetJ_sub_valuation_lt hz hw hneq (he ▸ h)

/-- Two periodic unit-branch trajectories with congruent starting invariants
have equal starting invariants. A step in either trajectory is given by
the `j`-invariant of the doubled point. -/
theorem modularJ_eq_of_unit_levelTwo_cycles (z w : ℕ → ℍ) {N : ℕ} (hN : 0 < N)
    (hz : ∀ n, v₂ (levelTwoAnalyticR (z n)) = 1)
    (hw : ∀ n, v₂ (levelTwoAnalyticR (w n)) = 1)
    (hzstep : ∀ n, modularJ (z (n + 1)) = modularJ (scalePoint 2 (by decide) (z n)))
    (hwstep : ∀ n, modularJ (w (n + 1)) = modularJ (scalePoint 2 (by decide) (w n)))
    (hzret : modularJ (z N) = modularJ (z 0)) (hwret : modularJ (w N) = modularJ (w 0))
    (hclose : v₂ (modularJ (z 0) - modularJ (w 0)) < 1) : modularJ (z 0) = modularJ (w 0) := by
  let d (n : ℕ) := v₂ (modularJ (z n) - modularJ (w n))
  have hstep (n : ℕ) (h : d n < 1) : d (n + 1) ≤ d n := by
    dsimp only [d]
    rw [hzstep, hwstep]
    by_cases he : modularJ (z n) = modularJ (w n)
    · rw [modularJ_scaleTwo_eq_of_modularJ_eq_of_units (hz n) (hw n) he, he, sub_self, sub_self]
    · exact (modularJ_scaleTwo_sub_valuation_lt (hz n) (hw n) he h).le
  have hlt (n : ℕ) : d n < 1 := by
    induction n with
    | zero => exact hclose
    | succ n ih => exact (hstep n ih).trans_lt ih
  have hanti : Antitone d := antitone_nat_of_succ_le (fun n ↦ hstep n (hlt n))
  by_contra! hne
  have hdrop := modularJ_scaleTwo_sub_valuation_lt (hz 0) (hw 0) hne hclose
  rw [← hzstep 0, ← hwstep 0] at hdrop
  have hn := hanti (show 1 ≤ N from hN)
  change v₂ (modularJ (z N) - modularJ (w N)) ≤ d 1 at hn
  rw [hzret, hwret] at hn
  exact (not_lt_of_ge hn) hdrop

end NewmanParity
