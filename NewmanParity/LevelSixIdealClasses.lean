module

public import NewmanParity.CMFormIdealClasses
public import NewmanParity.LevelSixCMPeriod
public import NewmanParity.LevelSixOrientedTraces
public import NewmanParity.LevelSixOrientationLifts

/-!
# Oriented level-six CM orbits are ideal classes

The map forgets the level structure and takes the class of the normalized
maximal-order lattice. For a fixed split orientation, every class occurs
and equality of classes forces an integral modular transformation to lie
in `Γ₀(6)`.
-/

public section

open NumberField
open scoped MatrixGroups

namespace NewmanParity

/-- Within a fixed split orientation, equality of ideal classes is precisely
the ordinary projective orbit relation. -/
theorem levelSixOrientedCMOrbitRel_iff_idealClass_eq {D : ℕ} (hd : 0 < D)
    (hD : D % 24 = 23) (hsq : Squarefree D) (β : ZMod 12) (Q R : LevelSixOrientedCMForm D β) :
    levelSixOrientedCMOrbitRel hd β Q R ↔
      Q.val.toPositiveCMForm.idealClass hd hD hsq =
        R.val.toPositiveCMForm.idealClass hd hD hsq := by
  rw [levelSixOrientedCMOrbitRel_iff, eq_comm, PositiveCMForm.idealClass_eq_iff,
    ← LevelSixCMForm.point_toPositiveCMForm, ← LevelSixCMForm.point_toPositiveCMForm]
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨γ, hγ⟩ := (mem_levelSixOrdinaryProjectiveGroup_iff g.val).mp g.property
    refine ⟨(γ : SL(2, ℤ)), ?_⟩
    change g.val (R.val.point hd) = Q.val.point hd at hg
    rw [← hγ, levelSixGammaPerm_eq_toPerm] at hg
    exact hg
  · rintro ⟨g, hg⟩
    have hΓ := R.val.mem_gamma0_of_smul_eq_of_orientation hd hD Q.val g hg
      (R.property.trans Q.property.symm)
    let γ : CongruenceSubgroup.Gamma0 6 := ⟨g, hΓ⟩
    let f : levelSixOrdinaryProjectiveGroup :=
      ⟨levelSixGammaPerm γ, (mem_levelSixOrdinaryProjectiveGroup_iff _).mpr ⟨γ, rfl⟩⟩
    refine ⟨f, ?_⟩
    change levelSixGammaPerm γ (R.val.point hd) = Q.val.point hd
    rw [levelSixGammaPerm_eq_toPerm]
    exact hg

/-- Forget the level structure and take the class of the associated ideal. -/
noncomputable def levelSixOrientedCMOrbit_idealClass {D : ℕ} (hd : 0 < D)
    (hD : D % 24 = 23) (hsq : Squarefree D) (β : ZMod 12) :
    LevelSixOrientedCMOrbit hd β → ClassGroup (𝓞 (CMField D)) :=
  Quotient.lift (fun Q ↦ Q.val.toPositiveCMForm.idealClass hd hD hsq)
    (fun Q R h ↦ (levelSixOrientedCMOrbitRel_iff_idealClass_eq hd hD hsq β Q R).mp h)

theorem levelSixOrientedCMOrbit_idealClass_mk {D : ℕ} (hd : 0 < D)
    (hD : D % 24 = 23) (hsq : Squarefree D) (β : ZMod 12) (Q : LevelSixOrientedCMForm D β) :
    levelSixOrientedCMOrbit_idealClass hd hD hsq β (Quotient.mk _ Q) =
      Q.val.toPositiveCMForm.idealClass hd hD hsq := by
  unfold levelSixOrientedCMOrbit_idealClass
  rfl

/-- Every ideal class occurs exactly once among level-six orbits with a
prescribed split orientation. -/
theorem levelSixOrientedCMOrbit_idealClass_bijective {D : ℕ} (hd : 0 < D)
    (hD : D % 24 = 23) (hsq : Squarefree D) (β : ZMod 12)
    (hβ : β = 1 ∨ β = 5 ∨ β = 7 ∨ β = 11) :
    Function.Bijective (levelSixOrientedCMOrbit_idealClass hd hD hsq β) := by
  constructor
  · intro q r
    refine Quotient.inductionOn₂ q r ?_
    intro Q R h
    rw [levelSixOrientedCMOrbit_idealClass_mk, levelSixOrientedCMOrbit_idealClass_mk] at h
    exact Quotient.sound ((levelSixOrientedCMOrbitRel_iff_idealClass_eq hd hD hsq β Q R).mpr h)
  · intro A
    obtain ⟨Q, hQ⟩ := surjective_positiveCMForm_idealClass D hd hD hsq A
    obtain ⟨R, g, hR, hRβ⟩ := Q.exists_levelSix_of_orientation hd hD β hβ
    let q : LevelSixOrientedCMForm D β := ⟨R, hRβ⟩
    refine ⟨Quotient.mk _ q, ?_⟩
    have he : Q.idealClass hd hD hsq = R.toPositiveCMForm.idealClass hd hD hsq :=
      (Q.idealClass_eq_iff R.toPositiveCMForm hd hD hsq).mpr
        ⟨g, by rw [hR, PositiveCMForm.point_slTransform]⟩
    exact (levelSixOrientedCMOrbit_idealClass_mk hd hD hsq β q).trans (he.symm.trans hQ)

/-- The fixed-orientation level-six CM orbits, with their actual form-to-ideal
map, are parametrized by the ideal classes of the maximal order. -/
noncomputable def levelSixOrientedOrbit_equiv_classGroup {D : ℕ} (hd : 0 < D)
    (hD : D % 24 = 23) (hsq : Squarefree D) (β : ZMod 12)
    (hβ : β = 1 ∨ β = 5 ∨ β = 7 ∨ β = 11) :
    LevelSixOrientedCMOrbit hd β ≃ ClassGroup (𝓞 (CMField D)) :=
  Equiv.ofBijective _ (levelSixOrientedCMOrbit_idealClass_bijective hd hD hsq β hβ)

theorem levelSixOrientedOrbit_equiv_classGroup_mk {D : ℕ} (hd : 0 < D)
    (hD : D % 24 = 23) (hsq : Squarefree D) (β : ZMod 12)
    (hβ : β = 1 ∨ β = 5 ∨ β = 7 ∨ β = 11) (Q : LevelSixOrientedCMForm D β) :
    levelSixOrientedOrbit_equiv_classGroup hd hD hsq β hβ (Quotient.mk _ Q) =
      Q.val.toPositiveCMForm.idealClass hd hD hsq :=
  levelSixOrientedCMOrbit_idealClass_mk hd hD hsq β Q

/-- The ideal class of an oriented orbit has the classical modular invariant
at the chosen representative of that actual orbit. -/
theorem levelSixOrientedOrbit_equiv_classGroup_modularJ {D : ℕ} (hd : 0 < D)
    (hD : D % 24 = 23) (hsq : Squarefree D) (β : ZMod 12)
    (hβ : β = 1 ∨ β = 5 ∨ β = 7 ∨ β = 11) (Q : LevelSixOrientedCMForm D β) :
    cmClassJ D (levelSixOrientedOrbit_equiv_classGroup hd hD hsq β hβ (Quotient.mk _ Q)) =
      ModularForm.E₄ (Q.val.point hd) ^ 3 / ModularForm.discriminant (Q.val.point hd) := by
  rw [levelSixOrientedOrbit_equiv_classGroup_mk, LevelSixCMForm.point_toPositiveCMForm]
  exact Q.val.toPositiveCMForm.cmClassJ_idealClass hd hD hsq

/-- Selecting a split orientation identifies the extended CM orbit set
with the same ideal class group. -/
noncomputable def levelSixOrbit_equiv_classGroup {D : ℕ} (hd : 0 < D)
    (hD : D % 24 = 23) (hsq : Squarefree D) (β : ZMod 12)
    (hβ : β = 1 ∨ β = 5 ∨ β = 7 ∨ β = 11) :
    LevelSixCMOrbit hd ≃ ClassGroup (𝓞 (CMField D)) :=
  (Equiv.ofBijective _ (levelSixOrientedCMOrbit_toExtended_bijective hd hD β hβ)).symm.trans
    (levelSixOrientedOrbit_equiv_classGroup hd hD hsq β hβ)

end NewmanParity
