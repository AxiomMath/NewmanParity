module

public import NewmanParity.LevelSixOrientedTraces
public import NewmanParity.LZRamifiedValue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Ordinary level-six stabilizers and the ramified distinction

There are no nontrivial projective `Γ₀(6)` stabilizers in the upper half-plane.
The extended group can have ramified stabilizers: at `[6,-4,1]` of discriminant
`-8`, the degree-two Atkin–Lehner element fixes the root but is not the identity.
-/

public section

open UpperHalfPlane ModularGroup
open scoped MatrixGroups

namespace NewmanParity

private theorem zmod_two_trace_obstruction : ∀ (a d : ZMod 2),
    a * d = 1 → a + d = 0 := by decide

private theorem zmod_three_trace_obstruction : ∀ (a d : ZMod 3),
    a * d = 1 → a + d ≠ 0 := by decide

/-- A determinant-one integral matrix in `Γ₀(6)` fixing a point in the open half-plane
equals `I` or `-I`. -/
theorem levelSixGammaVal_eq_one_or_neg_of_fix (g : CongruenceSubgroup.Gamma0 6) (z : ℍ)
    (hg : levelSixGammaPerm g z = z) : (g : SL(2, ℤ)) = 1 ∨ (g : SL(2, ℤ)) = -1 := by
  rw [levelSixGammaPerm_apply] at hg
  let A : SL(2, ℤ) := g
  let a := A 0 0
  let b := A 0 1
  let c := A 1 0
  let d := A 1 1
  have hdet : a * d - b * c = 1 := by simpa only [Matrix.det_fin_two] using A.det_coe
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    (CongruenceSubgroup.Gamma0_mem.mp g.property)
  change c = 6 * k at hk
  have hfix := congrArg (fun w : ℍ ↦ (w : ℂ)) hg
  rw [coe_specialLinearGroup_apply] at hfix
  have hfix' : ((a : ℂ) * (z : ℂ) + (b : ℂ)) / ((c : ℂ) * (z : ℂ) + (d : ℂ)) = z := by
    simpa [a, b, c, d, A] using hfix
  have hden : (c : ℂ) * (z : ℂ) + (d : ℂ) ≠ 0 := denom_ne_zero A z
  have hq : (c : ℂ) * (z : ℂ) ^ 2 + ((d : ℂ) - (a : ℂ)) * (z : ℂ) - (b : ℂ) = 0 := by
    linear_combination -(div_eq_iff hden).mp hfix'
  have hi : (2 * (c : ℝ) * z.re + (d : ℝ) - (a : ℝ)) * z.im = 0 := by
    have h := congrArg Complex.im hq
    simp [pow_two, Complex.mul_im, Complex.mul_re, Complex.add_im, Complex.sub_im] at h
    linear_combination h
  have hi' := (mul_eq_zero.mp hi).resolve_right z.im_pos.ne'
  have hr : (c : ℝ) * (z.re ^ 2 - z.im ^ 2) + ((d : ℝ) - (a : ℝ)) * z.re - (b : ℝ) = 0 := by
    have h := congrArg Complex.re hq
    simp [pow_two, Complex.mul_im, Complex.mul_re, Complex.add_re, Complex.sub_re] at h
    linear_combination h
  by_cases hc : c = 0
  · have hdaR : (d : ℝ) = (a : ℝ) := by simp [hc] at hi'; linarith
    have hda : d = a := by exact_mod_cast hdaR
    have hbR : (b : ℝ) = 0 := by simpa [hc, hda] using hr
    have hb : b = 0 := by exact_mod_cast hbR
    have ha : a ^ 2 = 1 := by simpa [hc, hda, pow_two] using hdet
    have hm : (A : Matrix (Fin 2) (Fin 2) ℤ) = !![a, b; c, d] := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    change A = 1 ∨ A = -1
    rcases sq_eq_one_iff.mp ha with h | h
    · left
      apply Subtype.ext
      rw [hm, hda, h, hb, hc]
      decide
    · right
      apply Subtype.ext
      rw [hm, hda, h, hb, hc]
      decide
  · exfalso
    have hdetR : (a : ℝ) * (d : ℝ) - (b : ℝ) * (c : ℝ) = 1 := by exact_mod_cast hdet
    have hdisc : ((a : ℝ) + (d : ℝ)) ^ 2 - 4 = -4 * (c : ℝ) ^ 2 * z.im ^ 2 := by
      linear_combination -4 * (c : ℝ) * hr + 4 * hdetR +
        (2 * (c : ℝ) * z.re + (d : ℝ) - (a : ℝ)) * hi'
    have hneg : 0 < (c : ℝ) ^ 2 * z.im ^ 2 :=
      mul_pos (sq_pos_of_ne_zero (by exact_mod_cast hc)) (sq_pos_of_ne_zero z.im_pos.ne')
    have hsmallR : ((a : ℝ) + (d : ℝ)) ^ 2 < (2 : ℝ) ^ 2 := by linarith
    have hsmallZ : (a + d) ^ 2 < (2 : ℤ) ^ 2 := by exact_mod_cast hsmallR
    have hsmall := sq_lt_sq.mp hsmallZ
    rw [abs_of_nonneg (by decide : (0 : ℤ) ≤ 2), abs_lt] at hsmall
    have h₂ : (c : ZMod 2) = 0 := by
      rw [hk, Int.cast_mul, show ((6 : ℤ) : ZMod 2) = 0 by decide, zero_mul]
    have h₃ : (c : ZMod 3) = 0 := by
      rw [hk, Int.cast_mul, show ((6 : ℤ) : ZMod 3) = 0 by decide, zero_mul]
    have hdet₂ : (a : ZMod 2) * (d : ZMod 2) = 1 := by
      simpa [h₂] using congrArg (Int.castRingHom (ZMod 2)) hdet
    have hdet₃ : (a : ZMod 3) * (d : ZMod 3) = 1 := by
      simpa [h₃] using congrArg (Int.castRingHom (ZMod 3)) hdet
    have ht₂ : ((a + d : ℤ) : ZMod 2) = 0 := by
      push_cast
      exact zmod_two_trace_obstruction _ _ hdet₂
    have ht₃ : ((a + d : ℤ) : ZMod 3) ≠ 0 := by
      push_cast
      exact zmod_three_trace_obstruction _ _ hdet₃
    rcases (show a + d = -1 ∨ a + d = 0 ∨ a + d = 1 by omega) with h | h | h
    · rw [h] at ht₂
      exact (by decide : ((-1 : ℤ) : ZMod 2) ≠ 0) ht₂
    · exact ht₃ (by rw [h]; norm_num)
    · rw [h] at ht₂
      exact (by decide : ((1 : ℤ) : ZMod 2) ≠ 0) ht₂

/-- A determinant-one integral matrix in `Γ₀(6)` fixing a point in the open half-plane
acts trivially there and everywhere else. -/
theorem levelSixGammaPerm_eq_one_of_fix (g : CongruenceSubgroup.Gamma0 6) (z : ℍ)
    (hg : levelSixGammaPerm g z = z) : levelSixGammaPerm g = 1 := by
  apply Equiv.ext
  intro w
  rw [levelSixGammaPerm_apply, Equiv.Perm.one_apply]
  rcases levelSixGammaVal_eq_one_or_neg_of_fix g z hg with h | h <;> simp [h]

/-- Every ordinary projective level-six CM stabilizer has order one. -/
theorem card_levelSixOrdinaryCMStabilizer {d : ℕ} (hd : 0 < d) (Q : LevelSixCMForm d) :
    Nat.card (levelSixOrdinaryCMStabilizer hd Q) = 1 := by
  have hone (g : levelSixOrdinaryCMStabilizer hd Q) : g = 1 := by
    obtain ⟨γ, hγ⟩ := (mem_levelSixOrdinaryProjectiveGroup_iff _).mp g.val.property
    have hfix := (mem_levelSixOrdinaryCMStabilizer_iff hd Q g.val).mp g.property
    rw [← hγ] at hfix
    exact Subtype.ext (Subtype.ext (hγ.symm.trans (levelSixGammaPerm_eq_one_of_fix γ _ hfix)))
  have : Subsingleton (levelSixOrdinaryCMStabilizer hd Q) :=
    ⟨fun g h ↦ (hone g).trans (hone h).symm⟩
  exact Nat.card_unique

/-- The split discriminant progression also has only trivial extended projective stabilizers. -/
theorem card_levelSixCMStabilizer_split {d : ℕ} (hd : 0 < d) (hD : d ≡ 23 [MOD 24])
    (Q : LevelSixCMForm d) : Nat.card (levelSixCMStabilizer hd Q) = 1 := by
  rw [← card_levelSixOrdinaryCMStabilizer_eq_extended hd hD, card_levelSixOrdinaryCMStabilizer]

private theorem levelSixAtkinPerm_two_ne_one : levelSixAtkinPerm false ≠ 1 := by
  let Q : LevelSixCMForm 23 := ⟨⟨6, 1, 1, by decide, by decide⟩, by decide⟩
  have hd : 0 < (23 : ℕ) := by decide
  intro h
  have he : Q.atkinLehnerTwo hd = Q := by
    apply LevelSixCMForm.point_injective hd
    rw [LevelSixCMForm.point_atkinLehnerTwo, ← levelSixAtkinPerm_false_apply, h,
      Equiv.Perm.one_apply]
  have ho := congrArg LevelSixCMForm.orientation he
  rw [LevelSixCMForm.orientation_atkinLehnerTwo] at ho
  have hQ : Q.orientation = 1 := by unfold LevelSixCMForm.orientation Q; decide
  rw [hQ] at ho
  exact (by decide : ¬((7 : ZMod 12) * 1 = 1)) ho

private theorem levelSixAtkinRepresentative_fixEight (b : Bool) :
    levelSixAtkinRepresentative b false (levelSixFormEight.point (by decide)) =
      levelSixFormEight.point (by decide) := by
  cases b
  · rw [levelSixAtkinRepresentative_zero, Equiv.Perm.one_apply]
  · rw [levelSixAtkinRepresentative_two, levelSixAtkinPerm_false_apply,
      atkinLehnerTwo_levelSixFormEight]

/-- The ramified form `[6,-4,1]` has extended projective stabilizer of order two.
Its ordinary projective stabilizer has order one by `card_levelSixOrdinaryCMStabilizer`. -/
theorem card_levelSixCMStabilizer_eight :
    Nat.card (levelSixCMStabilizer (by decide) levelSixFormEight) = 2 := by
  let S := levelSixCMStabilizer (by decide) levelSixFormEight
  let f (b : Bool) : S :=
    ⟨⟨levelSixAtkinRepresentative b false, levelSixAtkinRepresentative_mem b false⟩,
      (mem_levelSixCMStabilizer_iff _ _ _).mpr (levelSixAtkinRepresentative_fixEight b)⟩
  have h₁ : Function.Injective f := by
    intro a b h
    have h' := congrArg (fun g : S ↦ g.val.val) h
    change levelSixAtkinRepresentative a false = levelSixAtkinRepresentative b false at h'
    cases a <;> cases b
    · rfl
    · rw [levelSixAtkinRepresentative_zero, levelSixAtkinRepresentative_two] at h'
      exact (levelSixAtkinPerm_two_ne_one h'.symm).elim
    · rw [levelSixAtkinRepresentative_zero, levelSixAtkinRepresentative_two] at h'
      exact (levelSixAtkinPerm_two_ne_one h').elim
    · rfl
  have h₂ : Function.Surjective f := by
    intro g
    obtain ⟨γ, b, c, hg⟩ := levelSixProjectiveGroup_normalForm g.val.property
    have hfix := (mem_levelSixCMStabilizer_iff _ _ _).mp g.property
    rw [hg, Equiv.Perm.mul_apply] at hfix
    have hform :
        (levelSixFormEight.atkinRepresentative (by decide) b c).gammaTransform (by decide) γ =
          levelSixFormEight := by
      apply LevelSixCMForm.point_injective (by decide)
      rw [LevelSixCMForm.point_gammaTransform, LevelSixCMForm.point_atkinRepresentative,
        ← levelSixGammaPerm_apply]
      exact hfix
    have horient := congrArg LevelSixCMForm.orientation hform
    rw [LevelSixCMForm.orientation_gammaTransform,
      LevelSixCMForm.orientation_atkinRepresentative_eq, levelSixFormEight_orientation] at horient
    have hc : ∀ b c : Bool,
        (((if b then 7 else 1) * (if c then 5 else 1)) : ZMod 12) * 8 = 8 → c = false := by
      decide
    obtain rfl := hc b c horient
    rw [levelSixAtkinRepresentative_fixEight] at hfix
    have hγ := levelSixGammaPerm_eq_one_of_fix γ _ hfix
    refine ⟨b, Subtype.ext (Subtype.ext ?_)⟩
    change levelSixAtkinRepresentative b false = g.val.val
    rw [hg, hγ, one_mul]
  have hcard := Nat.card_congr (Equiv.ofBijective f ⟨h₁, h₂⟩)
  rw [show Nat.card Bool = 2 by rw [Nat.card_eq_fintype_card]; decide] at hcard
  exact hcard.symm

private def reduceTwelve : ZMod 24 →+* ZMod 12 :=
  ZMod.castHom (show 12 ∣ 24 by decide) (ZMod 12)

/-- At discriminant `-8` the two possible orientations are four and eight. -/
theorem LevelSixCMForm.orientation_eight (Q : LevelSixCMForm 8) :
    Q.orientation = 4 ∨ Q.orientation = 8 := by
  have h := Q.square_middleCoeff.trans (by decide : -(8 : ZMod 24) = 16)
  have hs : ∀ x : ZMod 24, x ^ 2 = 16 → reduceTwelve x = 4 ∨ reduceTwelve x = 8 := by decide
  simpa only [reduceTwelve, map_intCast, LevelSixCMForm.orientation] using hs _ h

/-- At discriminant `-15` the two possible orientations are three and nine. -/
theorem LevelSixCMForm.orientation_fifteen (Q : LevelSixCMForm 15) :
    Q.orientation = 3 ∨ Q.orientation = 9 := by
  have h := Q.square_middleCoeff.trans (by decide : -(15 : ZMod 24) = 9)
  have hs : ∀ x : ZMod 24, x ^ 2 = 9 → reduceTwelve x = 3 ∨ reduceTwelve x = 9 := by decide
  simpa only [reduceTwelve, map_intCast, LevelSixCMForm.orientation] using hs _ h

/-- At discriminant `-24` there is just one possible orientation. -/
theorem LevelSixCMForm.orientation_twentyFour (Q : LevelSixCMForm 24) : Q.orientation = 0 := by
  have h := Q.square_middleCoeff.trans (by decide : -(24 : ZMod 24) = 0)
  have hs : ∀ x : ZMod 24, x ^ 2 = 0 → reduceTwelve x = 0 := by decide
  simpa only [reduceTwelve, map_intCast, LevelSixCMForm.orientation] using hs _ h

/-- At discriminant `-15`, the degree-three generator no longer changes the orientation. -/
theorem LevelSixCMForm.atkinLehner_orientations_fifteen (Q : LevelSixCMForm 15) :
    (Q.atkinLehnerTwo (by decide)).orientation ≠ Q.orientation ∧
      (Q.atkinLehnerThree (by decide)).orientation = Q.orientation := by
  rw [orientation_atkinLehnerTwo, orientation_atkinLehnerThree]
  have h : ∀ b : ZMod 12, b = 3 ∨ b = 9 → 7 * b ≠ b ∧ 5 * b = b := by decide
  exact h _ Q.orientation_fifteen

/-- At discriminant `-24`, neither generator changes the orientation. -/
theorem LevelSixCMForm.atkinLehner_orientations_twentyFour (Q : LevelSixCMForm 24) :
    (Q.atkinLehnerTwo (by decide)).orientation = Q.orientation ∧
      (Q.atkinLehnerThree (by decide)).orientation = Q.orientation := by
  rw [orientation_atkinLehnerTwo, orientation_atkinLehnerThree, Q.orientation_twentyFour]
  simp

end NewmanParity
