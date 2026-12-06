import NewmanParity.CMHorizontalLift
import NewmanParity.CMLevelSixSpecialization

/-!
# The two horizontal directions and their residue coordinates

The order multiplier is either zero or one modulo three. Fricke exchanges
these choices. Consequently the full list of residues is the selected
level-six orientation and the inverses of those eta values.
-/

open NumberField ModularGroup UpperHalfPlane
open scoped MatrixGroups

namespace NewmanParity

local notation "K" => AlgebraicClosure ComplexTwoResidue
local notation "ρ" => complexTwoAlgClosedResidueMap
private abbrev SInt := integralClosure ℤ ℂ

/-- Orientation one is one of the split level-six orientations. -/
theorem levelSixOrientation_one : (1 : ZMod 12) = 1 ∨
    (1 : ZMod 12) = 5 ∨ (1 : ZMod 12) = 7 ∨ (1 : ZMod 12) = 11 := Or.inl rfl

section Split

variable {D : ℕ} (hd : 0 < D) (hD : D % 24 = 23) (hsq : Squarefree D)
local notation "Cl" => ClassGroup (𝓞 (CMField D))
local notation "Q₁" => cmClassOrientedForm hd hD hsq 1 levelSixOrientation_one

/-- The actual eta residue with the chosen orientation at three. -/
noncomputable def cmHorizontalResidue (A : Cl) : K :=
  cmOrientedClassReducedT hd hD hsq 1 levelSixOrientation_one ρ A

private noncomputable def classResidue (A : Cl) : K :=
  algebraMap ComplexTwoResidue K (cmClassJResidue hD hsq A)

include hd in
private theorem classResidue_injective : Function.Injective (classResidue hD hsq) :=
  (algebraMap ComplexTwoResidue K).injective.comp (cmClassJResidue_injective hd hD hsq)

/-- The chosen root-one form has order multiplier one modulo three. -/
theorem cmHorizontalForm_orderConstant_modThree (A : Cl) :
    ((Q₁ A).val.toPositiveCMForm.orderConstant : ZMod 3) = 1 := by
  let Q := (Q₁ A).val.toPositiveCMForm
  have h := (Q₁ A).property
  change (Q.b : ZMod 12) = 1 at h
  have hb : (Q.b : ZMod 3) = 1 := by
    simpa only [map_intCast, map_one] using
      congrArg (ZMod.castHom (show 3 ∣ 12 by decide) (ZMod 3)) h
  have h₂ := congrArg (fun n : ℤ ↦ (n : ZMod 3)) (Q.two_mul_orderConstant hD)
  simp only [Int.cast_mul, Int.cast_add, Int.cast_ofNat, Int.cast_one, hb] at h₂
  exact mul_left_cancel₀ (by decide : (2 : ZMod 3) ≠ 0) (h₂.trans (by decide))

include hD in
private theorem orderConstant_cases (Q : PositiveCMForm D) (hQ : (3 : ℤ) ∣ Q.a) :
    (Q.orderConstant : ZMod 3) = 0 ∨ (Q.orderConstant : ZMod 3) = 1 := by
  have he := Q.orderConstant_root_mod hD 3 hQ
  rw [cmShift_zmod_eq_zero_of_eq_two_or_three D 3 hD (Or.inr rfl)] at he
  have hm : (Q.orderConstant : ZMod 3) * ((Q.orderConstant : ZMod 3) - 1) = 0 := by
    linear_combination he
  simpa only [mul_eq_zero, sub_eq_zero] using hm

private theorem orientResidue_eq_of_form (Q : PositiveCMForm D) (hQ : (3 : ℤ) ∣ Q.a)
    (hm : (Q.orderConstant : ZMod 3) = 1)
    (ht : IsIntegral ℤ (levelThreeAnalyticT (Q.point hd))) :
    ρ ⟨levelThreeAnalyticT (Q.point hd), ht⟩ =
      cmHorizontalResidue hd hD hsq (Q.idealClass hd hD hsq) := by
  let A := Q.idealClass hd hD hsq
  let R := (Q₁ A).val.toPositiveCMForm
  have hR : (3 : ℤ) ∣ R.a := (by decide : (3 : ℤ) ∣ 6).trans (Q₁ A).val.level
  have hRcl : R.idealClass hd hD hsq = A := cmClassOrientedForm_idealClass hd hD hsq
    1 levelSixOrientation_one A
  have he := Q.levelThreeAnalyticT_eq_of_idealClass_eq R hd hD hsq hQ hR
    (hm.trans (cmHorizontalForm_orderConstant_modThree hd hD hsq A).symm) hRcl.symm
  have hr := cmOrientedClassT_eq_of_idealClass hd hD hsq 1 levelSixOrientation_one (Q₁ A)
  rw [hRcl] at hr
  exact congrArg ρ (Subtype.ext (he.trans hr.symm))

private def reverseForm (Q : PositiveCMForm D) (hQ : (3 : ℤ) ∣ Q.a) : PositiveCMForm D :=
  (Q.scalePeriods 3 (by decide) hQ).slTransform hd S

private theorem reverseForm_a (Q : PositiveCMForm D) (hQ : (3 : ℤ) ∣ Q.a) :
    (reverseForm hd Q hQ).a = 3 * Q.c := by
  unfold reverseForm
  rw [PositiveCMForm.slTransform_a]
  simp only [show S 1 1 = 0 by decide, show S 1 0 = 1 by decide, zero_pow (by decide : 2 ≠ 0),
    one_pow, mul_zero, mul_one, zero_mul, zero_add]
  rfl

private theorem reverseForm_b (Q : PositiveCMForm D) (hQ : (3 : ℤ) ∣ Q.a) :
    (reverseForm hd Q hQ).b = -Q.b := by
  unfold reverseForm
  rw [PositiveCMForm.slTransform_b]
  simp only [show S 1 1 = 0 by decide, show S 1 0 = 1 by decide, show S 0 1 = -1 by decide,
    show S 0 0 = 0 by decide, mul_zero, mul_one, mul_neg, neg_zero, zero_add, sub_zero,
    PositiveCMForm.scalePeriods_b]

include hD in
private theorem reverseForm_orderConstant (Q : PositiveCMForm D) (hQ : (3 : ℤ) ∣ Q.a) :
    (reverseForm hd Q hQ).orderConstant = 1 - Q.orderConstant := by
  have h₁ := Q.two_mul_orderConstant hD
  have h₂ := (reverseForm hd Q hQ).two_mul_orderConstant hD
  rw [reverseForm_b] at h₂
  omega

private theorem reverseForm_point (Q : PositiveCMForm D) (hQ : (3 : ℤ) ∣ Q.a) :
    (reverseForm hd Q hQ).point hd = levelThreeFricke (Q.point hd) := by
  rw [reverseForm, PositiveCMForm.point_slTransform, point_scalePeriods_three]
  rfl

private theorem reduce_eta_reverse (Q : PositiveCMForm D) (hQ : (3 : ℤ) ∣ Q.a)
    (ht : IsIntegral ℤ (levelThreeAnalyticT (Q.point hd)))
    (hr : IsIntegral ℤ (levelThreeAnalyticT ((reverseForm hd Q hQ).point hd))) :
    ρ ⟨levelThreeAnalyticT ((reverseForm hd Q hQ).point hd), hr⟩ =
      (ρ ⟨levelThreeAnalyticT (Q.point hd), ht⟩)⁻¹ := by
  let s : SInt := ⟨_, ht⟩
  let t : SInt := ⟨_, hr⟩
  have he : t * s = (729 : SInt) := by
    apply Subtype.ext
    change levelThreeAnalyticT ((reverseForm hd Q hQ).point hd) *
      levelThreeAnalyticT (Q.point hd) = ((729 : SInt) : ℂ)
    rw [reverseForm_point, levelThreeAnalyticT_fricke, div_mul_cancel₀ _
      (levelThreeAnalyticT_ne_zero _), show ((729 : SInt) : ℂ) = 729 from
      map_ofNat (integralClosure ℤ ℂ).val 729]
    norm_num
  apply eq_inv_of_mul_eq_one_left
  have h729 : (729 : K) = 1 := by
    rw [show (729 : K) = 364 * 2 + 1 by ring, CharP.ofNat_eq_zero K 2, mul_zero, zero_add]
  simpa only [s, t, map_mul, map_ofNat, h729] using congrArg ρ he

private theorem exists_cm_horizontal_residue_of_form (Q : PositiveCMForm D)
    (hQ : (3 : ℤ) ∣ Q.a) (ht : IsIntegral ℤ (levelThreeAnalyticT (Q.point hd))) :
    ∃ A : Cl, ρ ⟨levelThreeAnalyticT (Q.point hd), ht⟩ =
      cmHorizontalResidue hd hD hsq A ∨
      ρ ⟨levelThreeAnalyticT (Q.point hd), ht⟩ = (cmHorizontalResidue hd hD hsq A)⁻¹ := by
  rcases orderConstant_cases hD Q hQ with h | h
  · let R := reverseForm hd Q hQ
    have hR : (3 : ℤ) ∣ R.a := ⟨Q.c, reverseForm_a hd Q hQ⟩
    have hm : (R.orderConstant : ZMod 3) = 1 := by
      simp only [R, reverseForm_orderConstant hd hD, Int.cast_sub, Int.cast_one, h, sub_zero]
    have hr : IsIntegral ℤ (levelThreeAnalyticT (R.point hd)) :=
      isIntegral_levelThreeAnalyticT (R.isIntegral_modularJ hd hD hsq)
    refine ⟨R.idealClass hd hD hsq, Or.inr ?_⟩
    rw [← orientResidue_eq_of_form hd hD hsq R hR hm hr,
      reduce_eta_reverse hd Q hQ ht hr, inv_inv]
  · exact ⟨_, Or.inl (orientResidue_eq_of_form hd hD hsq Q hQ h ht)⟩

/-- Every common root of the two residue substitution equations is the
residue of the chosen direction on a class, or its inverse. -/
theorem exists_cmHorizontalResidue_of_pair (A B : Cl) {x : K} (hx : x ≠ 0)
    (hsource : (x + 1) ^ 4 / x ^ 3 = algebraMap _ _ (cmClassJResidue hD hsq A))
    (htarget : (x + 1) ^ 4 / x = algebraMap _ _ (cmClassJResidue hD hsq B)) :
    ∃ L : Cl, x = cmHorizontalResidue hd hD hsq L ∨
      x = (cmHorizontalResidue hd hD hsq L)⁻¹ := by
  obtain ⟨z, ht, hJ, hJ', hre⟩ :=
    exists_horizontal_period_of_residue_pair hd hD hsq A B hx hsource htarget
  let U := (Q₁ A).val.toPositiveCMForm
  let W := (Q₁ B).val.toPositiveCMForm
  have hu : modularJ (U.point hd) = cmClassJ D A := by
    have he := U.cmClassJ_idealClass hd hD hsq
    have hu' : U.idealClass hd hD hsq = A :=
      cmClassOrientedForm_idealClass hd hD hsq 1 levelSixOrientation_one A
    simpa only [modularJ, hu'] using he.symm
  have hw : modularJ (W.point hd) = cmClassJ D B := by
    have he := W.cmClassJ_idealClass hd hD hsq
    have hw' : W.idealClass hd hD hsq = B :=
      cmClassOrientedForm_idealClass hd hD hsq 1 levelSixOrientation_one B
    simpa only [modularJ, hw'] using he.symm
  obtain ⟨g, hg⟩ := (modularJ_eq_iff_exists_sl_smul _ _).mp (hu.trans hJ.symm)
  let Q := U.slTransform hd g
  have hQ : Q.point hd = z := (U.point_slTransform hd g).trans hg
  have he : modularJ (scalePoint 3 (by decide) (Q.point hd)) = modularJ (W.point hd) := by
    rw [hQ, hJ', hw]
  have ht' : IsIntegral ℤ (levelThreeAnalyticT (Q.point hd)) := by rwa [hQ]
  have htEq : (⟨levelThreeAnalyticT (Q.point hd), ht'⟩ : SInt) =
      ⟨levelThreeAnalyticT z, ht⟩ := Subtype.ext (congrArg levelThreeAnalyticT hQ)
  have hr : ρ (⟨levelThreeAnalyticT (Q.point hd), ht'⟩ : SInt) = x := by rw [htEq, hre]
  have hdiv := Q.dvd_leading_of_modularJ_scalePoint_eq W hd hD (by decide) he
  simpa only [hr] using exists_cm_horizontal_residue_of_form hd hD hsq Q hdiv ht'

private noncomputable def threePrimeClass (m : ℤ) : Cl :=
  ClassGroup.mk (CMField D) (cmOrientedFractionalIdeal D hD hsq 3 (by decide) m)

private theorem threePrimeClass_eq_of_form (Q : PositiveCMForm D)
    (hQ : (3 : ℤ) ∣ Q.a) (m : ℤ) (hm : (Q.orderConstant : ZMod 3) = m) :
    threePrimeClass hD hsq Q.orderConstant = threePrimeClass hD hsq m := by
  unfold threePrimeClass
  rw [cmOrientedFractionalIdeal_eq_of_eq_modThree D hD hsq _ _
    (Q.orderConstant_root_mod hD 3 hQ) hm]

/-- Reverse the selected complex mark at the class translated by the root-one
prime. This gives a form in the original class with root zero and with the
archived opposite eta residue. -/
theorem exists_cmOppositeHorizontalForm (A : Cl) :
    let p := ClassGroup.mk (CMField D) (cmOrientedFractionalIdeal D hD hsq 3 (by decide) 1)
    ∃ Q : PositiveCMForm D,
      Q.idealClass hd hD hsq = A ∧ (3 : ℤ) ∣ Q.a ∧ (Q.orderConstant : ZMod 3) = 0 ∧
      ρ ⟨levelThreeAnalyticT (Q.point hd),
        isIntegral_levelThreeAnalyticT (Q.isIntegral_modularJ hd hD hsq)⟩ =
        (cmHorizontalResidue hd hD hsq (A * p))⁻¹ := by
  let p := ClassGroup.mk (CMField D) (cmOrientedFractionalIdeal D hD hsq 3 (by decide) 1)
  let B := A * p
  let Q := (Q₁ B).val.toPositiveCMForm
  have hQ : (3 : ℤ) ∣ Q.a := (by decide : (3 : ℤ) ∣ 6).trans (Q₁ B).val.level
  let R := reverseForm hd Q hQ
  let T := Q.scalePeriods 3 (by decide) hQ
  have hRT : R.idealClass hd hD hsq = T.idealClass hd hD hsq :=
    ((T.idealClass_eq_iff R hd hD hsq).mpr ⟨S, (T.point_slTransform hd S).symm⟩).symm
  have hR : (3 : ℤ) ∣ R.a := ⟨Q.c, reverseForm_a hd Q hQ⟩
  have hm : (Q.orderConstant : ZMod 3) = 1 := cmHorizontalForm_orderConstant_modThree hd hD hsq B
  have hmR : (R.orderConstant : ZMod 3) = 0 := by
    simp only [R, reverseForm_orderConstant hd hD, Int.cast_sub, Int.cast_one, hm, sub_self]
  have hcl : Q.idealClass hd hD hsq = B := cmClassOrientedForm_idealClass hd hD hsq
    1 levelSixOrientation_one B
  have hTp : T.idealClass hd hD hsq = Q.idealClass hd hD hsq /
      threePrimeClass hD hsq Q.orderConstant :=
    Q.idealClass_scalePeriods hd hD hsq 3 (by decide) (by decide) hQ
  have hRcl : R.idealClass hd hD hsq = A := by
    rw [hRT, hTp, hcl, threePrimeClass_eq_of_form hD hsq Q hQ 1 hm]
    exact mul_div_cancel_right A p
  let ht := isIntegral_levelThreeAnalyticT (Q.isIntegral_modularJ hd hD hsq)
  let hr := isIntegral_levelThreeAnalyticT (R.isIntegral_modularJ hd hD hsq)
  have hT := orientResidue_eq_of_form hd hD hsq Q hQ hm ht
  rw [hcl] at hT
  refine ⟨R, hRcl, hR, hmR, ?_⟩
  rw [reduce_eta_reverse hd Q hQ ht hr, hT]

/-- At the common place above two, the eta coordinate evaluates at the source
and target classical modular invariants of the same analytic level-three pair. -/
theorem levelThreeAnalyticResidue_source_target (z : ℍ) (h₁ : IsIntegral ℤ (modularJ z))
    (h₂ : IsIntegral ℤ (modularJ (scalePoint 3 (by decide) z)))
    (ht : IsIntegral ℤ (levelThreeAnalyticT z)) :
    let t := ρ (⟨levelThreeAnalyticT z, ht⟩ : SInt)
    t ≠ 0 ∧ (t + 1) ^ 4 / t ^ 3 = ρ (⟨modularJ z, h₁⟩ : SInt) ∧
      (t + 1) ^ 4 / t = ρ (⟨modularJ (scalePoint 3 (by decide) z), h₂⟩ : SInt) := by
  let s : SInt := ⟨levelThreeAnalyticT z, ht⟩
  let j₁ : SInt := ⟨modularJ z, h₁⟩
  let j₂ : SInt := ⟨modularJ (scalePoint 3 (by decide) z), h₂⟩
  have h0 : ρ s ≠ 0 := by
    change algebraMap ComplexTwoResidue K (complexTwoResidueMap s) ≠ 0
    apply (map_ne_zero (algebraMap ComplexTwoResidue K)).mpr
    exact (complexTwoResidueMap_ne_zero_iff s).mpr
      (levelThreeAnalyticT_valuation_eq_one_of_isIntegral_source h₁)
  have hsource : (s + 27) * (s + 243) ^ 3 = j₁ * s ^ 3 := by
    apply Subtype.ext
    change (levelThreeAnalyticT z + 27) * (levelThreeAnalyticT z + 243) ^ 3 =
      modularJ z * levelThreeAnalyticT z ^ 3
    exact ((eq_div_iff (pow_ne_zero _ (levelThreeAnalyticT_ne_zero z))).mp
      (modularJ_eq_levelThreeSourceJ z)).symm
  have htarget : (s + 27) * (s + 3) ^ 3 = j₂ * s := by
    apply Subtype.ext
    change (levelThreeAnalyticT z + 27) * (levelThreeAnalyticT z + 3) ^ 3 =
      modularJ (scalePoint 3 (by decide) z) * levelThreeAnalyticT z
    exact ((eq_div_iff (levelThreeAnalyticT_ne_zero z)).mp
      (modularJ_scaleThree_eq_levelThreeTargetJ z)).symm
  have hodd (n : ℕ) (hn : n % 2 = 1) : (n : K) = 1 := by
    nth_rw 1 [show n = 2 * (n / 2) + 1 by omega]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
      CharP.ofNat_eq_zero K 2, zero_mul, zero_add]
  have h27 : (27 : K) = 1 := hodd 27 (by decide)
  have h243 : (243 : K) = 1 := hodd 243 (by decide)
  have h3 : (3 : K) = 1 := hodd 3 (by decide)
  change ρ s ≠ 0 ∧ (ρ s + 1) ^ 4 / (ρ s) ^ 3 = ρ j₁ ∧
    (ρ s + 1) ^ 4 / ρ s = ρ j₂
  refine ⟨h0, (div_eq_iff (pow_ne_zero _ h0)).mpr ?_, (div_eq_iff h0).mpr ?_⟩
  · simpa only [map_mul, map_pow, map_add, map_ofNat, h27, h243, pow_succ' (ρ s + 1) 3]
      using congrArg ρ hsource
  · simpa only [map_mul, map_pow, map_add, map_ofNat, h27, h3, pow_succ' (ρ s + 1) 3]
      using congrArg ρ htarget

private theorem residue_pair_of_form (Q : PositiveCMForm D) (hQ : (3 : ℤ) ∣ Q.a)
    (ht : IsIntegral ℤ (levelThreeAnalyticT (Q.point hd))) :
    let t := ρ (⟨levelThreeAnalyticT (Q.point hd), ht⟩ : SInt)
    t ≠ 0 ∧ (t + 1) ^ 4 / t ^ 3 = classResidue hD hsq (Q.idealClass hd hD hsq) ∧
      (t + 1) ^ 4 / t = classResidue hD hsq
        (Q.idealClass hd hD hsq / threePrimeClass hD hsq Q.orderConstant) := by
  let R := Q.scalePeriods 3 (by decide) hQ
  have h₁ := Q.isIntegral_modularJ hd hD hsq
  have h₂ := Q.isIntegral_modularJ_scalePoint hd hD hsq 3 (by decide) hQ
  have hJ₁ : modularJ (Q.point hd) = cmClassJ D (Q.idealClass hd hD hsq) :=
    (Q.cmClassJ_idealClass hd hD hsq).symm
  have hJ₂ : modularJ (scalePoint 3 (by decide) (Q.point hd)) =
      cmClassJ D (Q.idealClass hd hD hsq / threePrimeClass hD hsq Q.orderConstant) := by
    have he := Q.idealClass_scalePeriods hd hD hsq 3 (by decide) (by decide) hQ
    have he' : R.idealClass hd hD hsq =
        Q.idealClass hd hD hsq / threePrimeClass hD hsq Q.orderConstant := he
    have hR := R.cmClassJ_idealClass hd hD hsq
    simpa only [he', R, point_scalePeriods_three, modularJ] using hR.symm
  have hr₁ : ρ (⟨modularJ (Q.point hd), h₁⟩ : SInt) =
      classResidue hD hsq (Q.idealClass hd hD hsq) := congrArg ρ (Subtype.ext hJ₁)
  have hr₂ : ρ (⟨modularJ (scalePoint 3 (by decide) (Q.point hd)), h₂⟩ : SInt) =
      classResidue hD hsq (Q.idealClass hd hD hsq / threePrimeClass hD hsq Q.orderConstant) :=
    congrArg ρ (Subtype.ext hJ₂)
  simpa only [hr₁, hr₂] using levelThreeAnalyticResidue_source_target (Q.point hd) h₁ h₂ ht

private theorem horizontal_pair (A : Cl) :
    let t := cmHorizontalResidue hd hD hsq A
    t ≠ 0 ∧ (t + 1) ^ 4 / t ^ 3 = classResidue hD hsq A ∧
      (t + 1) ^ 4 / t = classResidue hD hsq (A / threePrimeClass hD hsq 1) := by
  let Q := (Q₁ A).val.toPositiveCMForm
  have hQ : (3 : ℤ) ∣ Q.a := (by decide : (3 : ℤ) ∣ 6).trans (Q₁ A).val.level
  have hcl : Q.idealClass hd hD hsq = A := cmClassOrientedForm_idealClass hd hD hsq
    1 levelSixOrientation_one A
  let ht := isIntegral_levelThreeAnalyticT (Q.isIntegral_modularJ hd hD hsq)
  have hT := orientResidue_eq_of_form hd hD hsq Q hQ
    (cmHorizontalForm_orderConstant_modThree hd hD hsq A) ht
  rw [hcl] at hT
  have hp := threePrimeClass_eq_of_form hD hsq Q hQ 1
    (cmHorizontalForm_orderConstant_modThree hd hD hsq A)
  simpa only [hT, hcl, hp] using residue_pair_of_form hd hD hsq Q hQ ht

/-- The selected horizontal quotient at three has the specified root-one target class. -/
theorem cmHorizontalResidue_source_target (A : Cl) :
    let t := cmHorizontalResidue hd hD hsq A
    t ≠ 0 ∧ (t + 1) ^ 4 / t ^ 3 = algebraMap ComplexTwoResidue K (cmClassJResidue hD hsq A) ∧
      (t + 1) ^ 4 / t = algebraMap ComplexTwoResidue K (cmClassJResidue hD hsq
        (A / ClassGroup.mk (CMField D) (cmOrientedFractionalIdeal D hD hsq 3 (by decide) 1))) :=
  horizontal_pair hd hD hsq A

/-- The selected eta residue is a unit, and its source and target are
both reduced classical singular moduli. -/
theorem cmHorizontalResidue_pair (A : Cl) :
    let t := cmHorizontalResidue hd hD hsq A
    t ≠ 0 ∧
    (∃ B : Cl, (t + 1) ^ 4 / t = algebraMap _ _ (cmClassJResidue hD hsq B)) ∧
    (t + 1) ^ 4 / t ^ 3 = algebraMap _ _ (cmClassJResidue hD hsq A) := by
  obtain ⟨h0, h₁, h₂⟩ := horizontal_pair hd hD hsq A
  exact ⟨h0, ⟨_, h₂⟩, h₁⟩

/-- Different source classes give different selected eta residues. -/
theorem cmHorizontalResidue_injective : Function.Injective (cmHorizontalResidue hd hD hsq) := by
  intro A B he
  apply classResidue_injective hd hD hsq
  rw [← (horizontal_pair hd hD hsq A).2.1, ← (horizontal_pair hd hD hsq B).2.1, he]

/-- No selected eta residue equals a reversed one. At a fixed source
the two distinct prime classes give distinct reduced targets. -/
theorem cmHorizontalResidue_ne_inv (A B : Cl) :
    cmHorizontalResidue hd hD hsq A ≠ (cmHorizontalResidue hd hD hsq B)⁻¹ := by
  intro he
  let Q := (Q₁ B).val.toPositiveCMForm
  have hQ : (3 : ℤ) ∣ Q.a := (by decide : (3 : ℤ) ∣ 6).trans (Q₁ B).val.level
  let R := reverseForm hd Q hQ
  have hR : (3 : ℤ) ∣ R.a := ⟨Q.c, reverseForm_a hd Q hQ⟩
  have hm : (R.orderConstant : ZMod 3) = 0 := by
    simp only [R, reverseForm_orderConstant hd hD, Int.cast_sub, Int.cast_one,
      cmHorizontalForm_orderConstant_modThree hd hD hsq B, sub_self, Q]
  let ht := isIntegral_levelThreeAnalyticT (Q.isIntegral_modularJ hd hD hsq)
  let hr := isIntegral_levelThreeAnalyticT (R.isIntegral_modularJ hd hD hsq)
  have hcl : Q.idealClass hd hD hsq = B := cmClassOrientedForm_idealClass hd hD hsq
    1 levelSixOrientation_one B
  have hT := orientResidue_eq_of_form hd hD hsq Q hQ
    (cmHorizontalForm_orderConstant_modThree hd hD hsq B) ht
  rw [hcl] at hT
  have he' := reduce_eta_reverse hd Q hQ ht hr
  rw [hT, ← he] at he'
  have hp := threePrimeClass_eq_of_form hD hsq R hR 0 (by simpa only [Int.cast_zero] using hm)
  obtain ⟨_, hrs, hrt⟩ := residue_pair_of_form hd hD hsq R hR hr
  rw [he'] at hrs hrt
  rw [hp] at hrt
  have hsource : A = R.idealClass hd hD hsq := classResidue_injective hd hD hsq
    ((horizontal_pair hd hD hsq A).2.1.symm.trans hrs)
  have htarget : A / threePrimeClass hD hsq 1 =
      R.idealClass hd hD hsq / threePrimeClass hD hsq 0 := classResidue_injective hd hD hsq
    ((horizontal_pair hd hD hsq A).2.2.symm.trans hrt)
  rw [← hsource, div_eq_mul_inv, div_eq_mul_inv] at htarget
  exact (cmOrientedFractionalIdeal_class_zero_ne_one D 3 hD hsq (Or.inr rfl) (by decide))
    (inv_injective (mul_left_cancel htarget)).symm

end Split

end NewmanParity
