import NewmanParity.CMLevelSixDescent
import NewmanParity.EtaReduction

/-!
# Degeneracy and Frobenius for the reduced class product

The pointwise pair identity does not assign either root to either pullback.
Products over the class group absorb the ideal translation and the Frobenius
permutation, preserving all multiplicities.
-/

open NumberField Polynomial UpperHalfPlane

namespace NewmanParity

private abbrev CMIntegers := integralClosure ℤ ℂ

private def cmInteger {z : ℂ} (hz : IsIntegral ℤ z) : CMIntegers := ⟨z, hz⟩

private theorem odd_cast_charTwo {K : Type*} [Field K] [CharP K 2]
    (n : ℕ) (h : n % 2 = 1) : (n : K) = 1 := by
  have he : n = n / 2 * 2 + 1 := by omega
  nth_rw 1 [he]
  push_cast
  rw [show (2 : K) = 0 by exact_mod_cast CharP.cast_eq_zero K 2, mul_zero, zero_add]

private theorem cmInteger_ratio_reduces_as_inv {K : Type*} [Field K] [CharP K 2]
    (ρ : CMIntegers →+* K) {n : ℕ} (hn : n % 2 = 1) {z : ℂ} (hz : z ≠ 0)
    (hi : IsIntegral ℤ z) (hi' : IsIntegral ℤ ((n : ℂ) / z)) :
    ρ (cmInteger hi') = (ρ (cmInteger hi))⁻¹ := by
  have he : cmInteger hi' * cmInteger hi = (n : CMIntegers) := by
    apply Subtype.ext
    change (n : ℂ) / z * z = ((n : CMIntegers) : ℂ)
    rw [div_mul_cancel₀ _ hz]
    exact (map_natCast (integralClosure ℤ ℂ).val n).symm
  apply eq_inv_of_mul_eq_one_left
  simpa only [map_mul, map_natCast, odd_cast_charTwo n hn] using congrArg ρ he

private theorem LevelSixCMForm.reduced_etaPair {D : ℕ} (Q : LevelSixCMForm D)
    (hd : 0 < D) (hD : D % 24 = 23) (hsq : Squarefree D)
    {K : Type*} [Field K] [CharP K 2] (ρ : CMIntegers →+* K) :
    let t₁ := ρ (cmInteger (Q.isIntegral_levelThree_values hd hD hsq).1)
    let t₂ := ρ (cmInteger (Q.isIntegral_levelThree_values hd hD hsq).2.1)
    let y := ρ (cmInteger (Q.isIntegral_levelSixAnalyticJ hd hD hsq))
    ({t₁ + t₁⁻¹, t₂ + t₂⁻¹} : Multiset K) = {y, y ^ 2} := by
  let z := Q.point hd
  let ht := (Q.isIntegral_levelThree_values hd hD hsq).1
  let hs := (Q.isIntegral_levelThree_values hd hD hsq).2.1
  obtain ⟨hu, hui⟩ := Q.isIntegral_levelSix_U_and_reciprocal hd hD hsq
  let hj := Q.isIntegral_levelSixAnalyticJ hd hD hsq
  let t₁ := ρ (cmInteger ht)
  let t₂ := ρ (cmInteger hs)
  let u := ρ (cmInteger hu)
  let y := ρ (cmInteger hj)
  have hprod : cmInteger ht * cmInteger hs = (cmInteger hu) ^ 3 :=
    Subtype.ext (levelThreeAnalyticT_mul_scalePoint_two z)
  have hsum : cmInteger ht + cmInteger hs = (cmInteger hu) ^ 2 + 9 * cmInteger hu := by
    apply Subtype.ext
    exact levelThreeAnalyticT_add_scalePoint_two z
  have hp : t₁ * t₂ = u ^ 3 := by
    simpa only [t₁, t₂, u, map_mul, map_pow] using congrArg ρ hprod
  have h9 : (9 : K) = 1 := odd_cast_charTwo 9 (by decide)
  have hs' : t₁ + t₂ = u ^ 2 + u := by
    simpa only [t₁, t₂, u, map_add, map_mul, map_pow, map_ofNat, h9, one_mul]
      using congrArg ρ hsum
  have h4 : (4 : K) = 0 := by
    rw [show (4 : K) = (2 : K) * 2 by ring, CharP.ofNat_eq_zero K 2, zero_mul]
  have hrec : ρ (cmInteger hui) = u⁻¹ := by
    exact cmInteger_ratio_reduces_as_inv ρ (n := 81) (by decide)
      (levelSixAnalyticU_ne_zero z) hu hui
  have hy : y = u + u⁻¹ := by
    have he : cmInteger hj = cmInteger hu + 4 + cmInteger hui := by
      apply Subtype.ext
      rfl
    simpa only [y, u, map_add, map_ofNat, h4, add_zero, hrec] using congrArg ρ he
  change ({t₁ + t₁⁻¹, t₂ + t₂⁻¹} : Multiset K) = {y, y ^ 2}
  rw [hy]
  exact etaPair_charTwo hp hs'

section Representatives

variable {D : ℕ} (hd : 0 < D) (hD : D % 24 = 23) (hsq : Squarefree D)
variable (β : ZMod 12) (hβ : β = 1 ∨ β = 5 ∨ β = 7 ∨ β = 11)

/-- A representative of the actual CM class at the specified split level-six orientation. -/
noncomputable def cmClassOrientedForm (A : ClassGroup (𝓞 (CMField D))) :
    LevelSixOrientedCMForm D β :=
  ((levelSixOrientedOrbit_equiv_classGroup hd hD hsq β hβ).symm A).out

/-- The oriented representative belongs to the prescribed ideal class. -/
theorem cmClassOrientedForm_idealClass (A : ClassGroup (𝓞 (CMField D))) :
    (cmClassOrientedForm hd hD hsq β hβ A).val.toPositiveCMForm.idealClass hd hD hsq = A := by
  let e := levelSixOrientedOrbit_equiv_classGroup hd hD hsq β hβ
  have he := @Quotient.out_eq _ (levelSixOrientedCMOrbitRel hd β) (e.symm A)
  exact (levelSixOrientedOrbit_equiv_classGroup_mk hd hD hsq β hβ _).symm.trans
    ((congrArg e he).trans (e.apply_symm_apply A))

private theorem cmClassOrientedForm_toExtended (A : ClassGroup (𝓞 (CMField D))) :
    Quotient.mk (levelSixCMOrbitRel hd) (cmClassOrientedForm hd hD hsq β hβ A).val =
      (levelSixOrbit_equiv_classGroup hd hD hsq β hβ).symm A := by
  let f := levelSixOrientedCMOrbit_toExtended hd β
  let e := levelSixOrientedOrbit_equiv_classGroup hd hD hsq β hβ
  change f (Quotient.mk _ (cmClassOrientedForm hd hD hsq β hβ A)) = _
  have he := @Quotient.out_eq _ (levelSixOrientedCMOrbitRel hd β) (e.symm A)
  exact (congrArg f he).trans (by rfl)

/-- All actual eta values at the fixed split orientation are algebraic integers. -/
theorem cmOrientedClassT_isIntegral (A : ClassGroup (𝓞 (CMField D))) :
    IsIntegral ℤ (cmOrientedClassT hd hD hsq β hβ A) := by
  let Q := cmClassOrientedForm hd hD hsq β hβ A
  have hA : Q.val.toPositiveCMForm.idealClass hd hD hsq = A :=
    cmClassOrientedForm_idealClass hd hD hsq β hβ A
  rw [← hA, cmOrientedClassT_eq_of_idealClass]
  exact (Q.val.isIntegral_levelThree_values hd hD hsq).1

/-- The residue of the actual eta coordinate on an ideal class at a fixed orientation. -/
noncomputable def cmOrientedClassReducedT {K : Type*} [Field K]
    (ρ : (integralClosure ℤ ℂ) →+* K) (A : ClassGroup (𝓞 (CMField D))) : K :=
  ρ (cmInteger (cmOrientedClassT_isIntegral hd hD hsq β hβ A))

/-- The characteristic-two class product formed from `t+t⁻¹` at the fixed orientation. -/
noncomputable def cmReducedEtaClassPolynomial {K : Type*} [Field K]
    (ρ : (integralClosure ℤ ℂ) →+* K) : Polynomial K :=
  ∏ A : ClassGroup (𝓞 (CMField D)),
    (X - C (cmOrientedClassReducedT hd hD hsq β hβ ρ A +
      (cmOrientedClassReducedT hd hD hsq β hβ ρ A)⁻¹))

private noncomputable def cmClassIntegralJ (A : ClassGroup (𝓞 (CMField D))) : CMIntegers :=
  let Q := cmClassOrientedForm hd hD hsq β hβ A
  cmInteger (Q.val.isIntegral_levelSixAnalyticJ hd hD hsq)

private theorem cmLevelSixClassPolynomialInt_map_eq_integral_prod :
    (cmLevelSixClassPolynomialInt hd hD hsq).map (Int.castRingHom CMIntegers) =
      ∏ A : ClassGroup (𝓞 (CMField D)), (X - C (cmClassIntegralJ hd hD hsq β hβ A)) := by
  let ι := (integralClosure ℤ ℂ).val.toRingHom
  apply Polynomial.map_injective ι Subtype.val_injective
  rw [Polynomial.map_map, RingHom.ext_int (ι.comp (Int.castRingHom CMIntegers))
    (Int.castRingHom ℂ), map_cmLevelSixClassPolynomialInt,
    cmLevelSixClassPolynomial_eq_prod_classGroup hd hD hsq β hβ, Polynomial.map_prod]
  apply Finset.prod_congr rfl
  intro A _
  rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, ← cmClassOrientedForm_toExtended,
    levelSixCMOrbitJ_mk]
  rfl

private theorem cmLevelSixClassPolynomialInt_map_eq_reduced_prod {K : Type*} [Field K]
    (ρ : CMIntegers →+* K) : (cmLevelSixClassPolynomialInt hd hD hsq).map (Int.castRingHom K) =
      ∏ A : ClassGroup (𝓞 (CMField D)), (X - C (ρ (cmClassIntegralJ hd hD hsq β hβ A))) := by
  have he := congrArg (Polynomial.map ρ)
    (cmLevelSixClassPolynomialInt_map_eq_integral_prod hd hD hsq β hβ)
  rw [Polynomial.map_map, RingHom.ext_int (ρ.comp (Int.castRingHom CMIntegers))
    (Int.castRingHom K)] at he
  simpa only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    using he

/-- The multiset product in the eta coordinate equals the reduction of the
actual integer level-six class product, even if reduced roots coincide. -/
theorem cmReducedEtaClassPolynomial_eq_map_levelSixClassPolynomialInt
    {K : Type*} [Field K] [CharP K 2] (ρ : (integralClosure ℤ ℂ) →+* K) :
    cmReducedEtaClassPolynomial hd hD hsq β hβ ρ =
      (cmLevelSixClassPolynomialInt hd hD hsq).map (Int.castRingHom K) := by
  classical
  let Cl := ClassGroup (𝓞 (CMField D))
  let Q := cmClassOrientedForm hd hD hsq β hβ
  let p := ClassGroup.mk (CMField D)
    (cmOrientedFractionalIdeal D hD hsq 2 (by decide) (Q (1 : Cl)).val.toPositiveCMForm.orderConstant)
  let t := cmOrientedClassReducedT hd hD hsq β hβ ρ
  let x (A : Cl) := t A + (t A)⁻¹
  let y (A : Cl) := ρ (cmClassIntegralJ hd hD hsq β hβ A)
  have hpair (A : Cl) : ({x A, x (A / p)} : Multiset K) = {y A, (y A) ^ 2} := by
    have hA := cmClassOrientedForm_idealClass hd hD hsq β hβ A
    have h₁ : cmOrientedClassT hd hD hsq β hβ A = levelThreeAnalyticT ((Q A).val.point hd) := by
      nth_rw 1 [← hA]
      exact cmOrientedClassT_eq_of_idealClass hd hD hsq β hβ (Q A)
    have h₂ : cmOrientedClassT hd hD hsq β hβ (A / p) =
        levelThreeAnalyticT (scalePoint 2 (by decide) ((Q A).val.point hd)) := by
      nth_rw 1 [← hA]
      exact cmOrientedClassT_translate_two hd hD hsq β hβ (Q A) (Q 1)
    have h₁' : t A = ρ (cmInteger ((Q A).val.isIntegral_levelThree_values hd hD hsq).1) :=
      congrArg ρ (Subtype.ext h₁)
    have h₂' : t (A / p) =
        ρ (cmInteger ((Q A).val.isIntegral_levelThree_values hd hD hsq).2.1) :=
      congrArg ρ (Subtype.ext h₂)
    simpa only [x, h₁', h₂', y, cmClassIntegralJ, Q] using
      (Q A).val.reduced_etaPair hd hD hsq ρ
  have hprod : (∏ A : Cl, ((X - C (x A)) * (X - C (x (A / p))))) =
      ∏ A : Cl, ((X - C (y A)) * (X - C ((y A) ^ 2))) := by
    apply Finset.prod_congr rfl
    intro A _
    simpa using congrArg (fun M : Multiset K ↦ (M.map fun z ↦ X - C z).prod) (hpair A)
  let P := (cmLevelSixClassPolynomialInt hd hD hsq).map (Int.castRingHom K)
  have hP : P = ∏ A : Cl, (X - C (y A)) :=
    cmLevelSixClassPolynomialInt_map_eq_reduced_prod hd hD hsq β hβ ρ
  have hx : (∏ A : Cl, (X - C (x (A / p)))) = ∏ A : Cl, (X - C (x A)) :=
    Fintype.prod_equiv (Equiv.divRight p) _ _ (fun _ ↦ rfl)
  have hy : (∏ A : Cl, (X - C ((y A) ^ 2))) = P := by
    have hh := congrArg (Polynomial.map (frobenius K 2)) hP
    rw [show P.map (frobenius K 2) = P by
      dsimp only [P]
      rw [Polynomial.map_map, RingHom.ext_int ((frobenius K 2).comp (Int.castRingHom K))
        (Int.castRingHom K)]] at hh
    simpa only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      frobenius_def] using hh.symm
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, hx, hy, ← hP] at hprod
  change (∏ A : Cl, (X - C (x A))) = P
  apply frobenius_inj (Polynomial K) 2
  simpa only [frobenius_def, sq] using hprod

end Representatives

end NewmanParity
