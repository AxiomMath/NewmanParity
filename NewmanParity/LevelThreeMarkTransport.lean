import NewmanParity.LevelThreeJ
import NewmanParity.LevelTwoJ
import Mathlib.Algebra.Group.End

/-!
# Transport of cyclic-three markings along cyclic double quotients

The four markings are the projective bottom rows modulo three. Each admits
an integral representative in `Γ₀(2)`. Under doubling, conjugation by
`diag(2,1)` is invertible modulo three; the subsequent change of period basis
acts bijectively on the target markings as well.
-/

open Matrix Matrix.SpecialLinearGroup UpperHalfPlane
open scoped MatrixGroups

namespace NewmanParity

private def markOfRow (c d : ZMod 3) : Fin 4 :=
  if c = 0 then 0 else if d = 0 then 1 else if c = d then 2 else 3

private theorem markOfRow_eq_iff : ∀ c d e f : ZMod 3,
    (c ≠ 0 ∨ d ≠ 0) → (e ≠ 0 ∨ f ≠ 0) →
    (markOfRow c d = markOfRow e f ↔ c * f - d * e = 0) := by decide

/-- The cyclic-three marking of a basis is its projective bottom row modulo three. -/
def levelThreeMark (g : SL(2, ℤ)) : Fin 4 := markOfRow (g 1 0) (g 1 1)

private theorem row_nonzero_mod_three (g : SL(2, ℤ)) :
    (g 1 0 : ZMod 3) ≠ 0 ∨ (g 1 1 : ZMod 3) ≠ 0 := by
  by_contra! h
  have hd : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using g.det_coe
  have he := congrArg (fun n : ℤ ↦ (n : ZMod 3)) hd
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_one, h.1, h.2, mul_zero, sub_self] at he
  exact zero_ne_one he

private theorem lowerLeft_mul_inv (g h : SL(2, ℤ)) :
    (g * h⁻¹) 1 0 = g 1 0 * h 1 1 - g 1 1 * h 1 0 := by
  rw [coe_mul, coe_inv, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  change g 1 0 * h 1 1 + g 1 1 * (-(h 1 0)) = _
  rw [mul_neg, sub_eq_add_neg]

private theorem levelThreeMark_eq_iff (g h : SL(2, ℤ)) :
    levelThreeMark g = levelThreeMark h ↔ (3 : ℤ) ∣ (g * h⁻¹) 1 0 := by
  rw [lowerLeft_mul_inv]
  have hcast := ZMod.intCast_zmod_eq_zero_iff_dvd (g 1 0 * h 1 1 - g 1 1 * h 1 0) 3
  change _ ↔ (3 : ℤ) ∣ g 1 0 * h 1 1 - g 1 1 * h 1 0 at hcast
  rw [← hcast]
  simp only [Int.cast_sub, Int.cast_mul, levelThreeMark]
  exact markOfRow_eq_iff _ _ _ _ (row_nonzero_mod_three g) (row_nonzero_mod_three h)

private def markRep (i : Fin 4) : SL(2, ℤ) :=
  if i = 0 then 1
  else if i = 1 then ⟨!![1, 1; 2, 3], by decide⟩
  else if i = 2 then ⟨!![1, 0; 4, 1], by decide⟩
  else ⟨!![1, 0; 2, 1], by decide⟩

private theorem levelThreeMark_rep (i : Fin 4) : levelThreeMark (markRep i) = i := by
  fin_cases i <;> decide

private def markHalfLower (i : Fin 4) : ℤ := if i = 0 then 0 else if i = 2 then 2 else 1

private theorem markHalfLower_eq (i : Fin 4) : 2 * markHalfLower i = markRep i 1 0 := by
  fin_cases i <;> decide

private def rescaledMarkRep (i : Fin 4) : SL(2, ℤ) :=
  rescaledMatrix (markRep i) 2 (markHalfLower i) (markHalfLower_eq i)

private theorem rescaledMarkRep_lowerLeft (i : Fin 4) :
    2 * rescaledMarkRep i 1 0 = markRep i 1 0 := markHalfLower_eq i

private theorem rescaledMarkRep_lowerRight (i : Fin 4) :
    rescaledMarkRep i 1 1 = markRep i 1 1 := rfl

private theorem levelThreeMark_rescaled_right_injective (g : SL(2, ℤ)) :
    Function.Injective (fun i ↦ levelThreeMark (rescaledMarkRep i * g⁻¹)) := by
  intro i j he
  have hd := (levelThreeMark_eq_iff _ _).mp he
  rw [_root_.mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left, lowerLeft_mul_inv] at hd
  have hm : (3 : ℤ) ∣ (markRep i * (markRep j)⁻¹) 1 0 := by
    rw [lowerLeft_mul_inv, ← rescaledMarkRep_lowerLeft i, ← rescaledMarkRep_lowerLeft j,
      ← rescaledMarkRep_lowerRight i, ← rescaledMarkRep_lowerRight j]
    rw [show (2 * rescaledMarkRep i 1 0) * rescaledMarkRep j 1 1 -
        rescaledMarkRep i 1 1 * (2 * rescaledMarkRep j 1 0) =
      2 * (rescaledMarkRep i 1 0 * rescaledMarkRep j 1 1 -
        rescaledMarkRep i 1 1 * rescaledMarkRep j 1 0) by ring]
    exact hd.mul_left 2
  simpa only [levelThreeMark_rep] using (levelThreeMark_eq_iff _ _).mpr hm

/-- The permutation of cyclic-three markings after one doubled period and
an integral change of basis on the target. -/
noncomputable def levelThreeMarkStep (g : SL(2, ℤ)) : Equiv.Perm (Fin 4) :=
  Equiv.ofBijective (fun i ↦ levelThreeMark (rescaledMarkRep i * g⁻¹))
    (Finite.injective_iff_bijective.mp (levelThreeMark_rescaled_right_injective g))

/-- Actual analytic period with the specified cyclic-three marking and the
same cyclic-two direction as the base period. -/
noncomputable def levelThreeMarkedPeriod (z : ℍ) (i : Fin 4) : ℍ := markRep i • z

/-- Marking a period does not change its source invariant. -/
theorem modularJ_levelThreeMarkedPeriod (z : ℍ) (i : Fin 4) :
    modularJ (levelThreeMarkedPeriod z i) = modularJ z := modularJ_smul _ _

/-- Marking a period does not change its level-two coordinate. -/
theorem levelTwoAnalyticR_levelThreeMarkedPeriod (z : ℍ) (i : Fin 4) :
    levelTwoAnalyticR (levelThreeMarkedPeriod z i) = levelTwoAnalyticR z :=
  levelTwoAnalyticR_smul _ ⟨_, (markHalfLower_eq i).symm⟩ _

/-- The cyclic-three marking also preserves the target invariant of the
selected double quotient. -/
theorem modularJ_scaleTwo_levelThreeMarkedPeriod (z : ℍ) (i : Fin 4) :
    modularJ (scalePoint 2 (by decide) (levelThreeMarkedPeriod z i)) =
      modularJ (scalePoint 2 (by decide) z) := by
  rw [levelThreeMarkedPeriod, ← rescaledMatrix_smul _ _ (by decide)
    (markHalfLower i) (markHalfLower_eq i), modularJ_smul]

/-- The cyclic-three marking of an arbitrary integral change of basis is
represented by one of these four actual marked periods. -/
theorem levelThreeAnalyticT_smul_eq_markedPeriod (g : SL(2, ℤ)) (z : ℍ) :
    levelThreeAnalyticT (g • z) =
      levelThreeAnalyticT (levelThreeMarkedPeriod z (levelThreeMark g)) := by
  let p := markRep (levelThreeMark g)
  have hp : (3 : ℤ) ∣ (p * g⁻¹) 1 0 := (levelThreeMark_eq_iff _ _).mp (levelThreeMark_rep _)
  have he : (p * g⁻¹) • (g • z) = p • z := by rw [← mul_smul, inv_mul_cancel_right]
  exact (levelThreeAnalyticT_smul _ hp _).symm.trans (congrArg levelThreeAnalyticT he)

private theorem scalePoint_three_two (z : ℍ) :
    scalePoint 3 (by decide) (scalePoint 2 (by decide) z) =
      scalePoint 2 (by decide) (scalePoint 3 (by decide) z) := by
  apply UpperHalfPlane.ext
  simp only [coe_scalePoint, ← mul_assoc, mul_comm (3 : ℂ) 2, Nat.cast_ofNat]

/-- The target invariant of the transported cyclic-three marking is the
actual doubled target invariant. The equality is about period quotients,
not a relation inferred from residue values. -/
theorem modularJ_scaleThree_mark_step {g : SL(2, ℤ)} {z w : ℍ}
    (hg : g • scalePoint 2 (by decide) z = w) (i : Fin 4) :
    modularJ (scalePoint 3 (by decide)
      (levelThreeMarkedPeriod w (levelThreeMarkStep g i))) =
      modularJ (scalePoint 2 (by decide)
        (scalePoint 3 (by decide) (levelThreeMarkedPeriod z i))) := by
  let p := rescaledMarkRep i * g⁻¹
  let d := markRep (levelThreeMark p) * p⁻¹
  have hd : (3 : ℤ) ∣ d 1 0 := (levelThreeMark_eq_iff _ _).mp (levelThreeMark_rep _)
  obtain ⟨k, hk⟩ := hd
  have hp : p • w = scalePoint 2 (by decide) (levelThreeMarkedPeriod z i) := by
    rw [← hg, mul_smul, inv_smul_smul]
    exact rescaledMatrix_smul _ _ (by decide) _ _ _
  have he : d • (p • w) = levelThreeMarkedPeriod w (levelThreeMarkStep g i) := by
    change (markRep (levelThreeMark p) * p⁻¹) • (p • w) = markRep (levelThreeMark p) • w
    rw [← mul_smul, inv_mul_cancel_right]
  rw [← he, ← rescaledMatrix_smul d 3 (by decide) k hk.symm, modularJ_smul, hp,
    scalePoint_three_two]

end NewmanParity
