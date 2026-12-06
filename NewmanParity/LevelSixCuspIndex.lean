module

public import NewmanParity.LevelSixCuspRepresentatives
import all NewmanParity.LevelSixCuspRepresentatives
import all NewmanParity.LevelSixHauptmodulCusps
import all NewmanParity.EtaCusps
import Mathlib.Tactic.Linarith

/-!
# Distinct integral cusp representatives

Taking translations in a range given by the width makes the four cusp
families an exact transversal. The lower-left entry modulo six encodes
precisely the divisibility condition by the corresponding width.
-/

public section

open Matrix ModularGroup
open scoped MatrixGroups

namespace NewmanParity

/-- Indices for the ordinary left-coset transversal, with translations taken
strictly below the width of the chosen cusp. -/
abbrev LevelSixCuspIndex := {p : Fin 4 × Fin 6 // p.2.val < levelSixCuspWidth p.1}

/-- The actual width of the specified level-six cusp. -/
def LevelSixCuspIndex.width (p : LevelSixCuspIndex) : ℕ := levelSixCuspWidth p.val.1

/-- The integral representative of this ordinary left coset. -/
def LevelSixCuspIndex.matrix (p : LevelSixCuspIndex) : SL(2, ℤ) := cuspTranslate p.val

/-- All four widths are positive. -/
theorem LevelSixCuspIndex.width_pos (p : LevelSixCuspIndex) : 0 < p.width :=
  levelSixCuspWidth_pos p.val.1

/-- Each ordinary cusp width divides the level. -/
theorem LevelSixCuspIndex.width_dvd (p : LevelSixCuspIndex) : p.width ∣ 6 :=
  levelSixCuspWidth_dvd p.val.1

private theorem cuspTranslate_apply₁₀ (p : Fin 4 × Fin 6) :
    cuspTranslate p 1 0 = cuspBottomLeft p.1 := by
  simp only [cuspTranslate, Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T_zpow,
    Matrix.mul_apply, Fin.sum_univ_two, cuspRepresentative_apply₁₀]
  simp

private theorem cuspTranslate_apply₁₁ (p : Fin 4 × Fin 6) :
    cuspTranslate p 1 1 = cuspBottomRight p.1 + cuspBottomLeft p.1 * p.2.val := by
  simp only [cuspTranslate, Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T_zpow,
    Matrix.mul_apply, Fin.sum_univ_two, cuspRepresentative_apply₁₀, cuspRepresentative_apply₁₁]
  simp [add_comm]

private theorem cuspResidues_of_width : ∀ c d : ZMod 6, ∃ (i : Fin 4) (j : Fin 6),
    j.val < levelSixCuspWidth i ∧
      c * ((cuspBottomRight i : ZMod 6) + (cuspBottomLeft i : ZMod 6) * j.val) -
      d * (cuspBottomLeft i : ZMod 6) = 0 := by decide

private theorem cuspResidues_width_injective : ∀ (i k : Fin 4) (j l : Fin 6),
    j.val < levelSixCuspWidth i → l.val < levelSixCuspWidth k →
    (cuspBottomLeft i : ZMod 6) *
        ((cuspBottomRight k : ZMod 6) + (cuspBottomLeft k : ZMod 6) * l.val) -
      ((cuspBottomRight i : ZMod 6) + (cuspBottomLeft i : ZMod 6) * j.val) *
        (cuspBottomLeft k : ZMod 6) = 0 → i = k ∧ j = l := by decide

/-- The bounded translations at the four cusps exhaust the left cosets. -/
theorem exists_LevelSixCuspIndex (g : SL(2, ℤ)) :
    ∃ (p : LevelSixCuspIndex) (γ : CongruenceSubgroup.Gamma0 6),
      g = (γ : SL(2, ℤ)) * p.matrix := by
  obtain ⟨i, j, hwidth, hcross⟩ := cuspResidues_of_width (g 1 0) (g 1 1)
  let p : LevelSixCuspIndex := ⟨(i, j), hwidth⟩
  let γ := g * p.matrix⁻¹
  have hγ : (6 : ℤ) ∣ γ 1 0 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 1 0) 6).mp
    dsimp only [γ, p, LevelSixCuspIndex.matrix, cuspTranslate]
    rw [mul_inv_cusp_translate_apply₁₀, cuspRepresentative_apply₁₀,
      cuspRepresentative_apply₁₁]
    push_cast
    exact hcross
  refine ⟨p, gammaSixOfDvd γ hγ, ?_⟩
  change g = (g * p.matrix⁻¹) * p.matrix
  simp [mul_assoc]

/-- Two of the bounded representatives in the same ordinary left coset
have identical cusp and translation indices. -/
theorem LevelSixCuspIndex.eq_of_mul_inv_mem (p q : LevelSixCuspIndex)
    (h : (6 : ℤ) ∣ (p.matrix * q.matrix⁻¹) 1 0) : p = q := by
  have he := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 6).mpr h
  change ((p.matrix * (cuspRepresentative q.val.1 * T ^ (q.val.2.val : ℤ))⁻¹) 1 0 :
      ZMod 6) = 0 at he
  rw [mul_inv_cusp_translate_apply₁₀, cuspRepresentative_apply₁₀,
    cuspRepresentative_apply₁₁] at he
  have hm₀ : p.matrix 1 0 = cuspBottomLeft p.val.1 := cuspTranslate_apply₁₀ p.val
  have hm₁ : p.matrix 1 1 = cuspBottomRight p.val.1 + cuspBottomLeft p.val.1 * p.val.2.val :=
    cuspTranslate_apply₁₁ p.val
  rw [hm₀, hm₁] at he
  push_cast at he
  obtain ⟨hi, hj⟩ := cuspResidues_width_injective p.val.1 q.val.1 p.val.2 q.val.2
    p.property q.property he
  exact Subtype.ext (Prod.ext hi hj)

/-- In a determinant representative with this modular left factor, the
level condition on the first column is divisibility by the cusp width. -/
theorem LevelSixCuspIndex.dvd_lowerLeft_mul_iff (p : LevelSixCuspIndex) (a : ℤ) :
    (6 : ℤ) ∣ p.matrix 1 0 * a ↔ (p.width : ℤ) ∣ a := by
  change (6 : ℤ) ∣ cuspTranslate p.val 1 0 * a ↔ (levelSixCuspWidth p.val.1 : ℤ) ∣ a
  rw [cuspTranslate_apply₁₀]
  generalize p.val.1 = i
  fin_cases i
  · change (6 : ℤ) ∣ 0 * a ↔ (1 : ℤ) ∣ a
    simp
  · change (6 : ℤ) ∣ 1 * a ↔ (6 : ℤ) ∣ a
    simp
  · change (6 : ℤ) ∣ 3 * a ↔ (2 : ℤ) ∣ a
    omega
  · change (6 : ℤ) ∣ 2 * a ↔ (3 : ℤ) ∣ a
    omega

end NewmanParity
