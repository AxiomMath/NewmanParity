module

public import NewmanParity.LevelSixOrientations
import Mathlib.Tactic.FinCases

/-!
# Choosing a level-six orientation inside an integral modular orbit

The twelve rows of primitive bottom-row coordinates modulo six, up to units,
admit explicit integral determinant-one lifts. In the split progression, a
direction is isotropic with any prescribed split middle coefficient after
inverse substitution.
-/

public section

open scoped MatrixGroups

namespace NewmanParity

/-- Integral lifts of the twelve directions in `ℙ¹(ℤ/6ℤ)`. -/
private def levelSixBasisChanges : Fin 12 → Matrix (Fin 2) (Fin 2) ℤ :=
  ![!![1, 0; 0, 1], !![0, -1; 1, 0], !![0, -1; 1, 1], !![0, -1; 1, 2],
    !![0, -1; 1, -3], !![0, -1; 1, -2], !![-1, 0; 1, -1], !![1, 0; 2, 1],
    !![-1, 1; 2, -3], !![-1, 0; 2, -1], !![1, 0; -3, 1], !![-1, -1; 3, 2]]

private theorem det_levelSixBasisChanges (i : Fin 12) : (levelSixBasisChanges i).det = 1 := by
  fin_cases i <;> decide

private def newLeading (a b c : ℤ) (g : Matrix (Fin 2) (Fin 2) ℤ) : ℤ :=
  a * (g 1 1) ^ 2 + b * (g 1 1) * (-g 1 0) + c * (g 1 0) ^ 2

private def newMiddle (a b c : ℤ) (g : Matrix (Fin 2) (Fin 2) ℤ) : ℤ :=
  -(2 * a * (g 1 1) * (g 0 1)) + b * (g 0 0 * g 1 1 + g 0 1 * g 1 0) -
    2 * c * (g 1 0) * (g 0 0)

private def splitOrientations : Fin 4 → ℤ := ![1, 5, 7, 11]

private theorem exists_direction_of_orientation :
    ∀ (a : Fin 6) (b : Fin 12) (c : Fin 6) (i : Fin 4),
      ((b.val : ℤ) ^ 2 - 4 * (a.val : ℤ) * (c.val : ℤ)) % 24 = 1 →
      ∃ j : Fin 12, newLeading a.val b.val c.val (levelSixBasisChanges j) % 6 = 0 ∧
        newMiddle a.val b.val c.val (levelSixBasisChanges j) % 12 = splitOrientations i := by
  decide

private theorem newLeading_mod (a b c : ℤ) (g : Matrix (Fin 2) (Fin 2) ℤ) :
    newLeading a b c g % 6 = newLeading (a % 6) (b % 12) (c % 6) g % 6 := by
  apply Int.modEq_iff_dvd.mpr
  refine ⟨- (a / 6) * (g 1 1) ^ 2 - 2 * (b / 12) * (g 1 1) * (-g 1 0) -
    (c / 6) * (g 1 0) ^ 2, ?_⟩
  unfold newLeading
  linear_combination (g 1 1) ^ 2 * (Int.emod_add_mul_ediv a 6) +
    (g 1 1) * (-g 1 0) * (Int.emod_add_mul_ediv b 12) +
    (g 1 0) ^ 2 * (Int.emod_add_mul_ediv c 6)

private theorem newMiddle_mod (a b c : ℤ) (g : Matrix (Fin 2) (Fin 2) ℤ) :
    newMiddle a b c g % 12 = newMiddle (a % 6) (b % 12) (c % 6) g % 12 := by
  apply Int.modEq_iff_dvd.mpr
  refine ⟨(a / 6) * (g 1 1) * (g 0 1) - (b / 12) * (g 0 0 * g 1 1 + g 0 1 * g 1 0) +
    (c / 6) * (g 1 0) * (g 0 0), ?_⟩
  unfold newMiddle
  linear_combination -2 * (g 1 1) * (g 0 1) * (Int.emod_add_mul_ediv a 6) +
    (g 0 0 * g 1 1 + g 0 1 * g 1 0) * (Int.emod_add_mul_ediv b 12) -
    2 * (g 1 0) * (g 0 0) * (Int.emod_add_mul_ediv c 6)

private theorem discr_mod (a b c : ℤ) :
    (b ^ 2 - 4 * a * c) % 24 = ((b % 12) ^ 2 - 4 * (a % 6) * (c % 6)) % 24 := by
  have ha := Int.emod_add_mul_ediv a 6
  have hb := Int.emod_add_mul_ediv b 12
  have hc := Int.emod_add_mul_ediv c 6
  apply Int.modEq_iff_dvd.mpr
  refine ⟨- (b % 12) * (b / 12) - 6 * (b / 12) ^ 2 +
      (a % 6) * (c / 6) + (a / 6) * (c % 6) + 6 * (a / 6) * (c / 6), ?_⟩
  calc
    _ = (b % 12) ^ 2 - 4 * (a % 6) * (c % 6) -
        ((b % 12 + 12 * (b / 12)) ^ 2 -
          4 * (a % 6 + 6 * (a / 6)) * (c % 6 + 6 * (c / 6))) := by
        rw [ha, hb, hc]
    _ = _ := by ring

private def coefficientResidue (n : ℕ) (hn : n ≠ 0) (a : ℤ) : Fin n :=
  ⟨(a % (n : ℤ)).toNat, by
    have hlt := Int.emod_lt_of_pos a (show (0 : ℤ) < n by exact_mod_cast Nat.pos_of_ne_zero hn)
    omega⟩

private theorem coefficientResidue_coe (n : ℕ) (hn : n ≠ 0) (a : ℤ) :
    (((coefficientResidue n hn a).val : ℕ) : ℤ) = a % (n : ℤ) :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hn))

/-- Every positive form in the split progression is integrally equivalent to a
level-six form of any prescribed split orientation. -/
theorem PositiveCMForm.exists_levelSix_of_orientation {D : ℕ} (Q : PositiveCMForm D)
    (hd : 0 < D) (hD : D % 24 = 23) (β : ZMod 12)
    (hβ : β = 1 ∨ β = 5 ∨ β = 7 ∨ β = 11) :
    ∃ (R : LevelSixCMForm D) (g : SL(2, ℤ)),
      R.toPositiveCMForm = Q.slTransform hd g ∧ R.orientation = β := by
  let a := coefficientResidue 6 (by decide) Q.a
  let b := coefficientResidue 12 (by decide) Q.b
  let c := coefficientResidue 6 (by decide) Q.c
  have ha : (a.val : ℤ) = Q.a % 6 := coefficientResidue_coe 6 _ Q.a
  have hb : (b.val : ℤ) = Q.b % 12 := coefficientResidue_coe 12 _ Q.b
  have hc : (c.val : ℤ) = Q.c % 6 := coefficientResidue_coe 6 _ Q.c
  have hsplit : ((b.val : ℤ) ^ 2 - 4 * (a.val : ℤ) * (c.val : ℤ)) % 24 = 1 := by
    rw [ha, hb, hc, ← discr_mod, Q.disc]
    omega
  have hi : ∃ i : Fin 4, (splitOrientations i : ZMod 12) = β := by
    rcases hβ with rfl | rfl | rfl | rfl
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨3, by decide⟩
  obtain ⟨i, hi⟩ := hi
  obtain ⟨j, hj₁, hj₂⟩ := exists_direction_of_orientation a b c i hsplit
  let g : SL(2, ℤ) := ⟨levelSixBasisChanges j, det_levelSixBasisChanges j⟩
  let S := Q.slTransform hd g
  have h₁ : S.a = newLeading Q.a Q.b Q.c (levelSixBasisChanges j) := Q.slTransform_a hd g
  have h₂ : S.b = newMiddle Q.a Q.b Q.c (levelSixBasisChanges j) := Q.slTransform_b hd g
  have hlevel : (6 : ℤ) ∣ S.a := by
    apply Int.dvd_of_emod_eq_zero
    rw [h₁, newLeading_mod, ← ha, ← hb, ← hc, hj₁]
  refine ⟨⟨S, hlevel⟩, g, rfl, ?_⟩
  change (S.b : ZMod 12) = β
  rw [← hi]
  apply (ZMod.intCast_eq_intCast_iff _ _ _).mpr
  change S.b % 12 = splitOrientations i % 12
  rw [h₂, newMiddle_mod, ← ha, ← hb, ← hc, hj₂]
  fin_cases i <;> decide

end NewmanParity
