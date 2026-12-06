module

public import NewmanParity.LevelSixOrientations
import Mathlib.Tactic.Group

/-!
# Projective Atkin–Lehner cosets at level six

The two projective involutions normalize the congruence subgroup and commute modulo it.
Their ordered products therefore give four coset representatives.
-/

public section

open UpperHalfPlane
open scoped MatrixGroups

namespace NewmanParity

private noncomputable def optionalAtkin (atThree useIt : Bool) : Equiv.Perm ℍ :=
  if useIt then levelSixAtkinPerm atThree else 1

/-- The ordered product of the chosen Atkin–Lehner generators, with both exponents zero or one. -/
noncomputable def levelSixAtkinRepresentative (atTwo atThree : Bool) : Equiv.Perm ℍ :=
  optionalAtkin false atTwo * optionalAtkin true atThree

private theorem optionalAtkin_gamma (p b : Bool) (g : CongruenceSubgroup.Gamma0 6) :
    ∃ h : CongruenceSubgroup.Gamma0 6, optionalAtkin p b * levelSixGammaPerm g =
      levelSixGammaPerm h * optionalAtkin p b := by
  cases b
  · exact ⟨g, by simp [optionalAtkin]⟩
  · exact levelSixAtkinPerm_mul_gamma0 p g

private def HasNormalForm (f : Equiv.Perm ℍ) : Prop :=
  ∃ (g : CongruenceSubgroup.Gamma0 6) (b c : Bool),
    f = levelSixGammaPerm g * levelSixAtkinRepresentative b c

private theorem hasNormalForm_one : HasNormalForm 1 := by
  exact ⟨1, false, false, by simp [levelSixAtkinRepresentative, optionalAtkin]⟩

private theorem hasNormalForm_mul_gamma {f : Equiv.Perm ℍ} (hf : HasNormalForm f)
    (g : CongruenceSubgroup.Gamma0 6) : HasNormalForm (f * levelSixGammaPerm g) := by
  obtain ⟨h, b, c, rfl⟩ := hf
  obtain ⟨g₃, hg₃⟩ := optionalAtkin_gamma true c g
  obtain ⟨g₂, hg₂⟩ := optionalAtkin_gamma false b g₃
  refine ⟨h * g₂, b, c, ?_⟩
  simp only [levelSixAtkinRepresentative, map_mul]
  calc
    _ = levelSixGammaPerm h * (optionalAtkin false b *
        (optionalAtkin true c * levelSixGammaPerm g)) := by group
    _ = levelSixGammaPerm h * ((optionalAtkin false b * levelSixGammaPerm g₃) *
        optionalAtkin true c) := by rw [hg₃, mul_assoc]
    _ = _ := by rw [hg₂]; group

private theorem hasNormalForm_mul_three {f : Equiv.Perm ℍ} (hf : HasNormalForm f) :
    HasNormalForm (f * levelSixAtkinPerm true) := by
  obtain ⟨g, b, c, rfl⟩ := hf
  refine ⟨g, b, !c, ?_⟩
  cases c <;> simp [levelSixAtkinRepresentative, optionalAtkin, mul_assoc, levelSixAtkinPerm_sq]

private theorem hasNormalForm_mul_two {f : Equiv.Perm ℍ} (hf : HasNormalForm f) :
    HasNormalForm (f * levelSixAtkinPerm false) := by
  obtain ⟨g, b, c, rfl⟩ := hf
  obtain ⟨g', hg'⟩ := levelSixAtkinPerm_comm_mod_gamma0
  obtain ⟨h, hh⟩ := levelSixAtkinPerm_mul_gamma0 false g'
  cases c
  · refine ⟨g, !b, false, ?_⟩
    cases b <;> simp [levelSixAtkinRepresentative, optionalAtkin, mul_assoc, levelSixAtkinPerm_sq]
  · cases b
    · refine ⟨g * g', true, true, ?_⟩
      simp only [levelSixAtkinRepresentative, optionalAtkin, Bool.false_eq_true, ↓reduceIte,
        one_mul, mul_assoc, map_mul]
      rw [hg']
    · refine ⟨g * h, false, true, ?_⟩
      simp only [levelSixAtkinRepresentative, optionalAtkin, Bool.false_eq_true, ↓reduceIte,
        one_mul, mul_assoc, map_mul]
      rw [hg', ← mul_assoc (levelSixAtkinPerm false) (levelSixGammaPerm g'), hh]
      simp only [mul_assoc, levelSixAtkinPerm_sq, ← mul_assoc (levelSixAtkinPerm false), one_mul]

private theorem hasNormalForm_mul_atkin {f : Equiv.Perm ℍ} (hf : HasNormalForm f) (p : Bool) :
    HasNormalForm (f * levelSixAtkinPerm p) := by
  cases p
  · exact hasNormalForm_mul_two hf
  · exact hasNormalForm_mul_three hf

/-- Every extended projective transformation has an integral component followed by one of the
four ordered Atkin–Lehner representatives. -/
theorem levelSixProjectiveGroup_normalForm {f : Equiv.Perm ℍ}
    (hf : f ∈ levelSixProjectiveGroup) :
    ∃ (g : CongruenceSubgroup.Gamma0 6) (b c : Bool),
      f = levelSixGammaPerm g * levelSixAtkinRepresentative b c := by
  let K : Subgroup (Equiv.Perm ℍ) :=
    { carrier := { k | (∀ f, HasNormalForm f → HasNormalForm (f * k)) ∧
        (∀ f, HasNormalForm f → HasNormalForm (f * k⁻¹)) }
      one_mem' := ⟨fun f hf ↦ by simpa using hf, fun f hf ↦ by simpa using hf⟩
      mul_mem' := by
        intro a b ha hb
        exact ⟨fun f hf ↦ by rw [← mul_assoc]; exact hb.1 _ (ha.1 _ hf),
          fun f hf ↦ by rw [mul_inv_rev, ← mul_assoc]; exact ha.2 _ (hb.2 _ hf)⟩
      inv_mem' := by
        intro k hk
        exact ⟨hk.2, fun f hf ↦ by simpa only [inv_inv] using hk.1 f hf⟩ }
  have hK : levelSixProjectiveGroup ≤ K := by
    apply (levelSixProjectiveGroup_le_iff K).mpr
    refine ⟨fun g ↦ ⟨fun _ h ↦ hasNormalForm_mul_gamma h g, ?_⟩,
      fun p ↦ ⟨fun _ h ↦ hasNormalForm_mul_atkin h p, ?_⟩⟩
    · intro k hk
      rw [← map_inv]
      exact hasNormalForm_mul_gamma hk g⁻¹
    · intro k hk
      rw [levelSixAtkinPerm_inv]
      exact hasNormalForm_mul_atkin hk p
  have h : HasNormalForm (1 * f) := (hK hf).1 _ hasNormalForm_one
  simpa only [HasNormalForm, one_mul] using h

/-- The four normal-form representatives all belong to the extended group. -/
theorem levelSixAtkinRepresentative_mem (b c : Bool) :
    levelSixAtkinRepresentative b c ∈ levelSixProjectiveGroup := by
  exact levelSixProjectiveGroup.mul_mem
    (by cases b <;> simp [optionalAtkin, levelSixAtkinPerm_mem])
    (by cases c <;> simp [optionalAtkin, levelSixAtkinPerm_mem])

/-- The representative with both exponents zero is the identity. -/
theorem levelSixAtkinRepresentative_zero : levelSixAtkinRepresentative false false = 1 := by
  simp [levelSixAtkinRepresentative, optionalAtkin]

/-- The representative with only the degree-two exponent set. -/
theorem levelSixAtkinRepresentative_two :
    levelSixAtkinRepresentative true false = levelSixAtkinPerm false := by
  simp [levelSixAtkinRepresentative, optionalAtkin]

/-- Apply an ordered Atkin–Lehner representative to an actual level-six form. -/
def LevelSixCMForm.atkinRepresentative {d : ℕ} (hd : 0 < d) (Q : LevelSixCMForm d)
    (b c : Bool) : LevelSixCMForm d :=
  let R := if c then Q.atkinLehnerThree hd else Q
  if b then R.atkinLehnerTwo hd else R

/-- The ordered representative acts on CM points by its fractional linear map. -/
theorem LevelSixCMForm.point_atkinRepresentative {d : ℕ} (hd : 0 < d) (Q : LevelSixCMForm d)
    (b c : Bool) : (Q.atkinRepresentative hd b c).point hd =
      levelSixAtkinRepresentative b c (Q.point hd) := by
  cases b <;> cases c <;>
    simp [atkinRepresentative, levelSixAtkinRepresentative, optionalAtkin,
      Equiv.Perm.mul_apply, Equiv.Perm.one_apply, point_atkinLehnerTwo, point_atkinLehnerThree,
      levelSixAtkinPerm_false_apply, levelSixAtkinPerm_true_apply]

private def atkinOrientationMultiplier (b c : Bool) : ZMod 12 :=
  (if b then 7 else 1) * (if c then 5 else 1)

private theorem LevelSixCMForm.orientation_atkinRepresentative {d : ℕ} (hd : 0 < d)
    (Q : LevelSixCMForm d) (b c : Bool) : (Q.atkinRepresentative hd b c).orientation =
      atkinOrientationMultiplier b c * Q.orientation := by
  cases b <;> cases c <;>
    simp [atkinRepresentative, atkinOrientationMultiplier, orientation_atkinLehnerTwo,
      orientation_atkinLehnerThree, mul_assoc]

/-- The ordered Atkin–Lehner action on the middle-coefficient orientation. -/
theorem LevelSixCMForm.orientation_atkinRepresentative_eq {d : ℕ} (hd : 0 < d)
    (Q : LevelSixCMForm d) (b c : Bool) : (Q.atkinRepresentative hd b c).orientation =
      ((if b then 7 else 1) * (if c then 5 else 1)) * Q.orientation := by
  simpa only [atkinOrientationMultiplier] using Q.orientation_atkinRepresentative hd b c

private theorem exists_orientation_multiplier : ∀ r s : ZMod 12,
    (r = 1 ∨ r = 5 ∨ r = 7 ∨ r = 11) → (s = 1 ∨ s = 5 ∨ s = 7 ∨ s = 11) →
    ∃ b c : Bool, atkinOrientationMultiplier b c * r = s := by decide

private theorem orientation_multiplier_eq_self : ∀ (r : ZMod 12) (b c : Bool),
    r = 1 ∨ r = 5 ∨ r = 7 ∨ r = 11 →
    atkinOrientationMultiplier b c * r = r → b = false ∧ c = false := by decide

/-- Every extended orbit in the split progression has a representative in each orientation. -/
theorem LevelSixCMForm.exists_levelSixCMOrbitRel_of_orientation {d : ℕ} (hd : 0 < d)
    (hD : d ≡ 23 [MOD 24]) (Q : LevelSixCMForm d) (β : ZMod 12)
    (hβ : β = 1 ∨ β = 5 ∨ β = 7 ∨ β = 11) :
    ∃ R : LevelSixCMForm d, R.orientation = β ∧ levelSixCMOrbitRel hd R Q := by
  obtain ⟨b, c, hb⟩ := exists_orientation_multiplier _ _ (Q.orientation_cases hD) hβ
  let R := Q.atkinRepresentative hd b c
  refine ⟨R, (Q.orientation_atkinRepresentative hd b c).trans hb,
    (levelSixCMOrbitRel_iff hd R Q).mpr ?_⟩
  exact ⟨⟨levelSixAtkinRepresentative b c, levelSixAtkinRepresentative_mem b c⟩,
    (Q.point_atkinRepresentative hd b c).symm⟩

/-- A projective transformation taking a split CM form to one of the same orientation belongs
already to the ordinary congruence subgroup. In particular this applies to point stabilizers. -/
theorem levelSixProjective_is_gamma_of_same_orientation {d : ℕ} (hd : 0 < d)
    (hD : d ≡ 23 [MOD 24]) (Q R : LevelSixCMForm d) (g : levelSixProjectiveGroup)
    (hg : g.val (R.point hd) = Q.point hd) (hQR : Q.orientation = R.orientation) :
    ∃ γ : CongruenceSubgroup.Gamma0 6, g.val = levelSixGammaPerm γ := by
  obtain ⟨γ, b, c, he⟩ := levelSixProjectiveGroup_normalForm g.property
  have ht : (R.atkinRepresentative hd b c).gammaTransform hd γ = Q := by
    apply LevelSixCMForm.point_injective hd
    rw [LevelSixCMForm.point_gammaTransform, LevelSixCMForm.point_atkinRepresentative,
      ← levelSixGammaPerm_apply, ← Equiv.Perm.mul_apply, ← he]
    exact hg
  have hϕ := congrArg LevelSixCMForm.orientation ht
  rw [LevelSixCMForm.orientation_gammaTransform, LevelSixCMForm.orientation_atkinRepresentative,
    hQR] at hϕ
  obtain ⟨rfl, rfl⟩ := orientation_multiplier_eq_self _ _ _ (R.orientation_cases hD) hϕ
  exact ⟨γ, by simpa only [levelSixAtkinRepresentative_zero, mul_one] using he⟩

/-- All actual projective stabilizers at level six are finite, even at elliptic or
ramified points. Each of the four representatives leaves only a finite integral fibre. -/
theorem finite_levelSixCMStabilizer {d : ℕ} (hd : 0 < d) (Q : LevelSixCMForm d) :
    Finite (levelSixCMStabilizer hd Q) := by
  let z := Q.point hd
  let w (p : Bool × Bool) := levelSixAtkinRepresentative p.1 p.2 z
  let T (p : Bool × Bool) := {g : CongruenceSubgroup.Gamma0 6 // (g : SL(2, ℤ)) • w p = z}
  have (p : Bool × Bool) : Finite (T p) := by
    have := finite_sl₂_smul_fiber (w p) z
    exact Finite.of_injective
      (fun g : T p ↦ (⟨(g.val : SL(2, ℤ)), g.property⟩ : {g : SL(2, ℤ) // g • w p = z}))
      (fun _ _ h ↦ Subtype.ext (Subtype.ext
        (congrArg (fun v : {g : SL(2, ℤ) // g • w p = z} ↦ v.val) h)))
  let f (x : Σ p, T p) : levelSixCMStabilizer hd Q :=
    ⟨⟨levelSixGammaPerm x.2.val * levelSixAtkinRepresentative x.1.1 x.1.2,
      levelSixProjectiveGroup.mul_mem (levelSixGammaPerm_mem x.2.val)
        (levelSixAtkinRepresentative_mem x.1.1 x.1.2)⟩,
      (mem_levelSixCMStabilizer_iff hd Q _).mpr (by
        simpa only [Equiv.Perm.mul_apply, levelSixGammaPerm_apply] using x.2.property)⟩
  apply Finite.of_surjective f
  intro m
  obtain ⟨g, b, c, hm⟩ := levelSixProjectiveGroup_normalForm m.val.property
  have hfix := (mem_levelSixCMStabilizer_iff hd Q m.val).mp m.property
  rw [hm, Equiv.Perm.mul_apply, levelSixGammaPerm_apply] at hfix
  refine ⟨⟨(b, c), ⟨g, hfix⟩⟩, ?_⟩
  exact Subtype.ext (Subtype.ext hm.symm)

end NewmanParity
