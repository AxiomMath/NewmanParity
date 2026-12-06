import NewmanParity.CMLevelSixIntegrality
import NewmanParity.CMLevelThreeTranslation

/-!
# The geometric level-six class product

Its factors are indexed by the actual extended orbits, each once. At a
fixed split orientation, it can equivalently be indexed by maximal-order
ideal classes, with the second level-three coordinate given by translation
by the inverse of the chosen prime above two.
-/

open NumberField Polynomial
open scoped BigOperators

namespace NewmanParity

/-- The level-three eta coordinate descends to the ordinary level-six orbit. -/
noncomputable def levelSixOrientedOrbitT {D : ℕ} (hd : 0 < D) (β : ZMod 12) :
    LevelSixOrientedCMOrbit hd β → ℂ :=
  Quotient.lift (fun Q ↦ levelThreeAnalyticT (Q.val.point hd)) (by
    intro Q R h
    obtain ⟨g, hg⟩ := (levelSixOrientedCMOrbitRel_iff hd β Q R).mp h
    obtain ⟨γ, hγ⟩ := (mem_levelSixOrdinaryProjectiveGroup_iff g.val).mp g.property
    change g.val (R.val.point hd) = Q.val.point hd at hg
    rw [← hγ, levelSixGammaPerm_eq_toPerm] at hg
    rw [← hg]
    exact levelThreeAnalyticT_smul γ.val ((show (3 : ℤ) ∣ 6 by decide).trans
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
        (CongruenceSubgroup.Gamma0_mem.mp γ.property))) (R.val.point hd))

/-- The descended coordinate is the actual eta value on every representative. -/
theorem levelSixOrientedOrbitT_mk {D : ℕ} (hd : 0 < D) (β : ZMod 12)
    (Q : LevelSixOrientedCMForm D β) :
    levelSixOrientedOrbitT hd β (Quotient.mk _ Q) = levelThreeAnalyticT (Q.val.point hd) := rfl

/-- The actual eta coordinate attached to a class with the chosen split orientation. -/
noncomputable def cmOrientedClassT {D : ℕ} (hd : 0 < D) (hD : D % 24 = 23) (hsq : Squarefree D)
    (β : ZMod 12) (hβ : β = 1 ∨ β = 5 ∨ β = 7 ∨ β = 11)
    (A : ClassGroup (𝓞 (CMField D))) : ℂ :=
  levelSixOrientedOrbitT hd β ((levelSixOrientedOrbit_equiv_classGroup hd hD hsq β hβ).symm A)

/-- Evaluation of the class coordinate is independent of the representative. -/
theorem cmOrientedClassT_eq_of_idealClass {D : ℕ} (hd : 0 < D) (hD : D % 24 = 23)
    (hsq : Squarefree D) (β : ZMod 12) (hβ : β = 1 ∨ β = 5 ∨ β = 7 ∨ β = 11)
    (Q : LevelSixOrientedCMForm D β) :
    cmOrientedClassT hd hD hsq β hβ (Q.val.toPositiveCMForm.idealClass hd hD hsq) =
      levelThreeAnalyticT (Q.val.point hd) := by
  let e := levelSixOrientedOrbit_equiv_classGroup hd hD hsq β hβ
  let q : LevelSixOrientedCMOrbit hd β := Quotient.mk _ Q
  have he : e q = Q.val.toPositiveCMForm.idealClass hd hD hsq :=
    levelSixOrientedOrbit_equiv_classGroup_mk hd hD hsq β hβ Q
  change levelSixOrientedOrbitT hd β (e.symm _) = _
  rw [← he, e.symm_apply_apply]
  exact levelSixOrientedOrbitT_mk hd β Q

/-- The second eta pullback is a translated value of the class coordinate.
The prime above two can be selected using any representative of the orientation. -/
theorem cmOrientedClassT_translate_two {D : ℕ} (hd : 0 < D) (hD : D % 24 = 23)
    (hsq : Squarefree D) (β : ZMod 12) (hβ : β = 1 ∨ β = 5 ∨ β = 7 ∨ β = 11)
    (Q R : LevelSixOrientedCMForm D β) :
    cmOrientedClassT hd hD hsq β hβ (Q.val.toPositiveCMForm.idealClass hd hD hsq /
      ClassGroup.mk (CMField D)
        (cmOrientedFractionalIdeal D hD hsq 2 (by decide) R.val.toPositiveCMForm.orderConstant)) =
      levelThreeAnalyticT (scalePoint 2 (by decide) (Q.val.point hd)) := by
  let e := levelSixOrientedOrbit_equiv_classGroup hd hD hsq β hβ
  let P := cmOrientedFractionalIdeal D hD hsq 2 (by decide) R.val.toPositiveCMForm.orderConstant
  let A := Q.val.toPositiveCMForm.idealClass hd hD hsq / ClassGroup.mk (CMField D) P
  change cmOrientedClassT hd hD hsq β hβ A = _
  obtain ⟨S, hS⟩ := Quotient.exists_rep (e.symm A)
  have hSA : S.val.toPositiveCMForm.idealClass hd hD hsq = A := by
    rw [← levelSixOrientedOrbit_equiv_classGroup_mk hd hD hsq β hβ S]
    change e (Quotient.mk _ S) = A
    rw [hS, Equiv.apply_symm_apply]
  rw [← hSA, cmOrientedClassT_eq_of_idealClass]
  symm
  apply Q.val.levelThreeAnalyticT_double_eq_of_idealClass hd hD hsq S.val
    (Q.property.trans S.property.symm)
  rw [hSA]
  change Q.val.toPositiveCMForm.idealClass hd hD hsq /
    ClassGroup.mk (CMField D) P = _
  rw [Q.val.orientedFractionalIdeal_eq_of_orientation hD hsq R.val
    (Q.property.trans R.property.symm) 2 (by decide) (by decide)]

/-- The complex product defining `H_D^*`. Each actual extended orbit
contributes one factor, even when values coincide. -/
noncomputable def cmLevelSixClassPolynomial {D : ℕ} (hd : 0 < D) : Polynomial ℂ :=
  letI : Finite (LevelSixCMOrbit hd) := finite_levelSixCMOrbit hd
  letI := Fintype.ofFinite (LevelSixCMOrbit hd)
  ∏ Q : LevelSixCMOrbit hd, (X - C (levelSixCMOrbitJ hd Q))

/-- The geometric level-six class product is monic. -/
theorem cmLevelSixClassPolynomial_monic {D : ℕ} (hd : 0 < D) :
    (cmLevelSixClassPolynomial hd).Monic := by
  unfold cmLevelSixClassPolynomial
  exact monic_prod_of_monic _ _ fun Q _ ↦ monic_X_sub_C (levelSixCMOrbitJ hd Q)

/-- Every complex root value in the level-six class product is integral. -/
theorem levelSixCMOrbitJ_isIntegral {D : ℕ} (hd : 0 < D) (hD : D % 24 = 23)
    (hsq : Squarefree D) (Q : LevelSixCMOrbit hd) : IsIntegral ℤ (levelSixCMOrbitJ hd Q) := by
  refine Quotient.inductionOn Q ?_
  intro R
  rw [levelSixCMOrbitJ_mk]
  exact R.isIntegral_levelSixAnalyticJ hd hD hsq

set_option maxHeartbeats 800000 in
-- Elaborating integrality for the polynomial product requires extra heartbeats.
/-- The complex product has algebraic-integer coefficients.
Descent to integer coefficients also requires Galois stability. -/
theorem cmLevelSixClassPolynomial_coeff_isIntegral {D : ℕ} (hd : 0 < D)
    (hD : D % 24 = 23) (hsq : Squarefree D) (n : ℕ) :
    IsIntegral ℤ ((cmLevelSixClassPolynomial hd).coeff n) := by
  let : Finite (LevelSixCMOrbit hd) := finite_levelSixCMOrbit hd
  let : Fintype (LevelSixCMOrbit hd) := Fintype.ofFinite (LevelSixCMOrbit hd)
  unfold cmLevelSixClassPolynomial
  refine Polynomial.isIntegral_coeff_prod (R := ℤ) (S := ℂ) Finset.univ
    (fun Q ↦ X - C (levelSixCMOrbitJ hd Q)) ?_ n
  intro Q _ k
  rw [coeff_sub]
  apply IsIntegral.sub
  · rw [coeff_X]
    split <;> first | exact isIntegral_one | exact isIntegral_zero
  · rw [coeff_C]
    split
    · exact levelSixCMOrbitJ_isIntegral hd hD hsq Q
    · exact isIntegral_zero

/-- Fixing any split orientation identifies the factors with the ideal classes. -/
theorem cmLevelSixClassPolynomial_eq_prod_classGroup {D : ℕ} (hd : 0 < D)
    (hD : D % 24 = 23) (hsq : Squarefree D) (β : ZMod 12)
    (hβ : β = 1 ∨ β = 5 ∨ β = 7 ∨ β = 11) :
    cmLevelSixClassPolynomial hd = ∏ A : ClassGroup (𝓞 (CMField D)),
      (X - C (levelSixCMOrbitJ hd ((levelSixOrbit_equiv_classGroup hd hD hsq β hβ).symm A))) := by
  let : Finite (LevelSixCMOrbit hd) := finite_levelSixCMOrbit hd
  let : Fintype (LevelSixCMOrbit hd) := Fintype.ofFinite (LevelSixCMOrbit hd)
  unfold cmLevelSixClassPolynomial
  apply Fintype.prod_equiv (levelSixOrbit_equiv_classGroup hd hD hsq β hβ)
  intro Q
  rw [Equiv.symm_apply_apply]

/-- The degree of the geometric class product is the maximal-order class number. -/
theorem cmLevelSixClassPolynomial_natDegree {D : ℕ} (hd : 0 < D)
    (hD : D % 24 = 23) (hsq : Squarefree D) :
    (cmLevelSixClassPolynomial hd).natDegree = cmClassNumber D := by
  rw [cmLevelSixClassPolynomial_eq_prod_classGroup hd hD hsq 1 (Or.inl rfl),
    Polynomial.natDegree_prod _ _ (fun _ _ ↦ (monic_X_sub_C _).ne_zero)]
  simp [cmClassNumber, NumberField.classNumber]

end NewmanParity
