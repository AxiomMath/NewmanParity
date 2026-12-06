import NewmanParity.CMLevelThreeTranslation
import NewmanParity.LevelSixIdealClasses
import NewmanParity.LevelTwoJ

/-!
# Cyclic degree-two steps on actual CM periods

A shear puts a split level-two form at level four without changing its
chosen direction. Consequently the two consecutive quotients in the
oriented ideal-class cycle are represented by the genuine nondual
pullbacks `z`, `2z`, and `4z`.
-/

open NumberField UpperHalfPlane
open scoped MatrixGroups

namespace NewmanParity

private def levelTwoShear : SL(2, ℤ) := ⟨!![1, 0; 2, 1], by decide⟩

/-- Lift the chosen degree-two direction to a cyclic degree-four direction
in the same ideal class, without changing its orientation modulo two. -/
theorem PositiveCMForm.exists_levelFour_of_two_dvd {D : ℕ} (Q : PositiveCMForm D)
    (hd : 0 < D) (hD : D % 24 = 23) (hsq : Squarefree D) (h₂ : (2 : ℤ) ∣ Q.a) :
    ∃ R : PositiveCMForm D, (4 : ℤ) ∣ R.a ∧
      (R.orderConstant : ZMod 2) = (Q.orderConstant : ZMod 2) ∧
      R.idealClass hd hD hsq = Q.idealClass hd hD hsq := by
  by_cases h₄ : (4 : ℤ) ∣ Q.a
  · exact ⟨Q, h₄, rfl, rfl⟩
  let R := Q.slTransform hd levelTwoShear
  have ha : R.a = Q.a - 2 * Q.b + 4 * Q.c := by
    rw [PositiveCMForm.slTransform_a]
    change Q.a * (1 : ℤ) ^ 2 + Q.b * 1 * (-2) + Q.c * (2 : ℤ) ^ 2 = _
    ring
  have hb : R.b = Q.b - 4 * Q.c := by
    rw [PositiveCMForm.slTransform_b]
    change -(2 * Q.a * 1 * 0) + Q.b * (1 * 1 + 0 * 2) - 2 * Q.c * 2 * 1 = _
    ring
  have hQ := Q.two_mul_orderConstant hD
  have hR := R.two_mul_orderConstant hD
  refine ⟨R, by omega, ?_, ?_⟩
  · apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr
    exact ⟨Q.c, by omega⟩
  · exact ((Q.idealClass_eq_iff R hd hD hsq).mpr ⟨_, (Q.point_slTransform hd _).symm⟩).symm

section Forms

variable {D : ℕ} (hd : 0 < D) (hD : D % 24 = 23) (hsq : Squarefree D)
variable (β : ZMod 12) (hβ : β = 1 ∨ β = 5 ∨ β = 7 ∨ β = 11)

private noncomputable def cmClassBaseForm (A : ClassGroup (𝓞 (CMField D))) :
    LevelSixOrientedCMForm D β :=
  ((levelSixOrientedOrbit_equiv_classGroup hd hD hsq β hβ).symm A).out

private theorem cmClassBaseForm_idealClass (A : ClassGroup (𝓞 (CMField D))) :
    (cmClassBaseForm hd hD hsq β hβ A).val.toPositiveCMForm.idealClass hd hD hsq = A := by
  let e := levelSixOrientedOrbit_equiv_classGroup hd hD hsq β hβ
  have he := @Quotient.out_eq _ (levelSixOrientedCMOrbitRel hd β) (e.symm A)
  exact (levelSixOrientedOrbit_equiv_classGroup_mk hd hD hsq β hβ _).symm.trans
    ((congrArg e he).trans (e.apply_symm_apply A))

/-- At a fixed orientation choose level-four period representatives of all
actual ideal classes. -/
noncomputable def cmClassTwoForm (A : ClassGroup (𝓞 (CMField D))) : PositiveCMForm D :=
  ((cmClassBaseForm hd hD hsq β hβ A).val.toPositiveCMForm.exists_levelFour_of_two_dvd
    hd hD hsq ((show (2 : ℤ) ∣ 6 by decide).trans
      (cmClassBaseForm hd hD hsq β hβ A).val.level)).choose

private theorem cmClassTwoForm_spec (A : ClassGroup (𝓞 (CMField D))) :
    let Q := cmClassTwoForm hd hD hsq β hβ A
    (4 : ℤ) ∣ Q.a ∧
      (Q.orderConstant : ZMod 2) =
        ((cmClassBaseForm hd hD hsq β hβ A).val.toPositiveCMForm.orderConstant : ZMod 2) ∧
      Q.idealClass hd hD hsq = A := by
  let B := cmClassBaseForm hd hD hsq β hβ A
  obtain ⟨h₄, hm, hcl⟩ := (B.val.toPositiveCMForm.exists_levelFour_of_two_dvd hd hD hsq
    ((show (2 : ℤ) ∣ 6 by decide).trans B.val.level)).choose_spec
  exact ⟨h₄, hm, hcl.trans (cmClassBaseForm_idealClass hd hD hsq β hβ A)⟩

/-- The chosen period represents the indicated ideal class. -/
theorem cmClassTwoForm_idealClass (A : ClassGroup (𝓞 (CMField D))) :
    (cmClassTwoForm hd hD hsq β hβ A).idealClass hd hD hsq = A :=
  (cmClassTwoForm_spec hd hD hsq β hβ A).2.2

/-- The chosen period admits the cyclic degree-four quotient. -/
theorem cmClassTwoForm_level (A : ClassGroup (𝓞 (CMField D))) :
    (4 : ℤ) ∣ (cmClassTwoForm hd hD hsq β hβ A).a :=
  (cmClassTwoForm_spec hd hD hsq β hβ A).1

/-- All the period representatives at this orientation select the same
split direction at two. -/
theorem cmClassTwoForm_orderConstant (A B : ClassGroup (𝓞 (CMField D))) :
    ((cmClassTwoForm hd hD hsq β hβ A).orderConstant : ZMod 2) =
      ((cmClassTwoForm hd hD hsq β hβ B).orderConstant : ZMod 2) := by
  rw [(cmClassTwoForm_spec hd hD hsq β hβ A).2.1,
    (cmClassTwoForm_spec hd hD hsq β hβ B).2.1]
  let Q := cmClassBaseForm hd hD hsq β hβ A
  let R := cmClassBaseForm hd hD hsq β hβ B
  have ho : Q.val.orientation = R.val.orientation := Q.property.trans R.property.symm
  simpa only [map_intCast] using congrArg (ZMod.castHom (show 2 ∣ 6 by decide) (ZMod 2))
    (Q.val.orderConstant_modSix_eq_of_orientation hD R.val ho)

/-- Translation by the inverse of the selected prime class above two. -/
noncomputable def cmClassTwoStep : Equiv.Perm (ClassGroup (𝓞 (CMField D))) :=
  Equiv.divRight (ClassGroup.mk (CMField D) (cmOrientedFractionalIdeal D hD hsq 2 (by decide)
    (cmClassTwoForm hd hD hsq β hβ 1).orderConstant))

/-- The next class's period and the actual doubled period are related by a
matrix in `Γ₀(2)`, with the successor cyclic direction preserved. -/
theorem exists_cmClassTwoStep_smul (A : ClassGroup (𝓞 (CMField D))) :
    ∃ g : SL(2, ℤ), (2 : ℤ) ∣ g 1 0 ∧
      g • scalePoint 2 (by decide) ((cmClassTwoForm hd hD hsq β hβ A).point hd) =
        (cmClassTwoForm hd hD hsq β hβ (cmClassTwoStep hd hD hsq β hβ A)).point hd := by
  let Q := cmClassTwoForm hd hD hsq β hβ A
  let R := cmClassTwoForm hd hD hsq β hβ (cmClassTwoStep hd hD hsq β hβ A)
  have h₄ := cmClassTwoForm_level hd hD hsq β hβ A
  have h₂ : (2 : ℤ) ∣ Q.a := (show (2 : ℤ) ∣ 4 by decide).trans h₄
  let T := Q.scalePeriods 2 (by decide) h₂
  have hTdiv : (2 : ℤ) ∣ T.a := by
    rw [Q.scalePeriods_a]
    change (4 : ℤ) ∣ Q.a at h₄
    omega
  have hm : T.orderConstant = Q.orderConstant := by rw [PositiveCMForm.orderConstant,
    PositiveCMForm.orderConstant, Q.scalePeriods_b]
  have hTR : (T.orderConstant : ZMod 2) = (R.orderConstant : ZMod 2) := by
    rw [hm]
    exact cmClassTwoForm_orderConstant hd hD hsq β hβ _ _
  have hP : cmOrientedFractionalIdeal D hD hsq 2 (by decide) Q.orderConstant =
      cmOrientedFractionalIdeal D hD hsq 2 (by decide)
        (cmClassTwoForm hd hD hsq β hβ 1).orderConstant := by
    apply Units.ext
    rw [coe_cmOrientedFractionalIdeal, coe_cmOrientedFractionalIdeal]
    rw [cmOrientedIdeal_eq_of_eq_mod D hD hsq 2 _ _
      (Q.orderConstant_root_mod hD 2 h₂) (cmClassTwoForm_orderConstant hd hD hsq β hβ A 1)]
  have hcl : T.idealClass hd hD hsq = R.idealClass hd hD hsq := by
    have he := Q.idealClass_scalePeriods hd hD hsq 2 (by decide) (by decide) h₂
    change T.idealClass hd hD hsq = _ at he
    rw [he, hP]
    dsimp only [Q, R]
    rw [cmClassTwoForm_idealClass, cmClassTwoForm_idealClass]
    rfl
  obtain ⟨g, hg⟩ := (T.idealClass_eq_iff R hd hD hsq).mp hcl
  have hRdiv : (2 : ℤ) ∣ R.a :=
    (show (2 : ℤ) ∣ 4 by decide).trans (cmClassTwoForm_level hd hD hsq β hβ _)
  refine ⟨g, T.dvd_lowerLeft_of_smul_eq_of_orderConstant R hd hD (by decide)
    hTdiv hRdiv hTR g hg, ?_⟩
  have hp : T.point hd = scalePoint 2 (by decide) (Q.point hd) := by
    apply UpperHalfPlane.ext
    simpa only [coe_scalePoint, Int.cast_ofNat, Nat.cast_ofNat] using
      Q.point_scalePeriods hd 2 (by decide) h₂
  rwa [← hp]

end Forms

end NewmanParity
