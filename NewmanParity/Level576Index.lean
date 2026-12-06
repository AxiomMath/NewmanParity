module

public import NewmanParity.Level72Index
import Mathlib.Tactic.LinearCombination

/-!
# The index bound at level 576

Above each coset at level 72 there are at most eight cosets at level
576. On `Γ₀(72)` normalize the bottom entry of the first column,
after dividing by 72, by the inverse of the top entry modulo 8.
-/

public section

namespace NewmanParity

open CongruenceSubgroup
open scoped MatrixGroups

private theorem gamma0_seventyTwo_dvd (A : Gamma0 72) : (72 : ℤ) ∣ A.val 1 0 := by
  have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp A.property)
  exact h

private def relativeColumn (A : Gamma0 72) : ZMod 8 :=
  ((A.val 1 0 / 72 : ℤ) : ZMod 8) * (A.val 1 1 : ZMod 8)

private theorem diagonal_mul_eq_one (A : Gamma0 72) : (A.val 0 0 : ZMod 8) * A.val 1 1 = 1 := by
  have hd : A.val 0 0 * A.val 1 1 - A.val 0 1 * A.val 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using A.val.det_coe
  have hz : (A.val 1 0 : ZMod 8) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (dvd_trans (by decide) (gamma0_seventyTwo_dvd A))
  simpa [hz] using congrArg (fun x : ℤ ↦ (x : ZMod 8)) hd

private theorem relativeColumn_eq_iff (A B : Gamma0 72) :
    relativeColumn A = relativeColumn B ↔ A⁻¹ * B ∈ (Gamma0 576).subgroupOf (Gamma0 72) := by
  have hentry : (A.val⁻¹ * B.val : SL(2, ℤ)) 1 0 =
      72 * (A.val 0 0 * (B.val 1 0 / 72) - (A.val 1 0 / 72) * B.val 0 0) := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    simp [Matrix.SpecialLinearGroup.SL2_inv_expl A.val]
    have ha := Int.ediv_mul_cancel (gamma0_seventyTwo_dvd A)
    have hb := Int.ediv_mul_cancel (gamma0_seventyTwo_dvd B)
    linear_combination (B.val 0 0) * ha - (A.val 0 0) * hb
  change relativeColumn A = relativeColumn B ↔ A.val⁻¹ * B.val ∈ Gamma0 576
  rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd, hentry,
    show ((576 : ℕ) : ℤ) = 72 * ((8 : ℕ) : ℤ) by decide,
    mul_dvd_mul_iff_left (by decide : (72 : ℤ) ≠ 0),
    ← ZMod.intCast_zmod_eq_zero_iff_dvd _ 8, Int.cast_sub, Int.cast_mul, Int.cast_mul, sub_eq_zero,
    relativeColumn, relativeColumn]
  constructor
  · intro h
    linear_combination -(A.val 0 0 : ZMod 8) * (B.val 0 0 : ZMod 8) * h +
      ((A.val 1 0 / 72 : ℤ) : ZMod 8) * (B.val 0 0 : ZMod 8) * diagonal_mul_eq_one A -
      ((B.val 1 0 / 72 : ℤ) : ZMod 8) * (A.val 0 0 : ZMod 8) * diagonal_mul_eq_one B
  · intro h
    linear_combination -(A.val 1 1 : ZMod 8) * (B.val 1 1 : ZMod 8) * h -
      ((A.val 1 0 / 72 : ℤ) : ZMod 8) * (A.val 1 1 : ZMod 8) * diagonal_mul_eq_one B +
      ((B.val 1 0 / 72 : ℤ) : ZMod 8) * (B.val 1 1 : ZMod 8) * diagonal_mul_eq_one A

/-- The index factor needed by the weight-eight comparison at level 576. -/
theorem gamma0_index_fiveSeventySix_le : (Gamma0 576).index ≤ 1152 := by
  let F : Gamma0 72 ⧸ (Gamma0 576).subgroupOf (Gamma0 72) → ZMod 8 :=
    Quotient.lift relativeColumn fun A B h ↦
      (relativeColumn_eq_iff A B).mpr (QuotientGroup.leftRel_apply.mp h)
  have hinj : Function.Injective F := by
    rintro ⟨A⟩ ⟨B⟩ h
    exact Quotient.sound (QuotientGroup.leftRel_apply.mpr ((relativeColumn_eq_iff A B).mp h))
  have h : (Gamma0 576).relIndex (Gamma0 72) ≤ 8 := by
    simpa only [Subgroup.relIndex, Subgroup.index_eq_card, Nat.card_zmod] using
      Nat.card_le_card_of_injective F hinj
  have hle : Gamma0 576 ≤ Gamma0 72 := by
    intro A hA
    rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd] at hA ⊢
    exact dvd_trans (by decide) hA
  rw [← Subgroup.relIndex_mul_index hle, gamma0_index_seventyTwo]
  omega

end NewmanParity
