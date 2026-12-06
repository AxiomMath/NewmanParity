import NewmanParity.CMDescent
import NewmanParity.CMGaloisTargetIsogenies
import NewmanParity.CMLevelSixClassProduct
import NewmanParity.CMLevelThreeEtaUniqueness
import NewmanParity.LevelSixHauptmodulFibers

/-!
# Integer coefficients of the actual extended level-six class product

Galois transport of the marked quotients determines the ordered `j`-pair
of each eta coordinate. Their symmetric ratio transports the actual
level-six invariant, hence permutes the distinct complex values and fixes
all coefficients. The algebraic-integer coefficients therefore lie in `ℤ`.
-/

open Polynomial UpperHalfPlane

namespace NewmanParity

private theorem galois_image_levelThreeAnalyticT {D : ℕ} (R : PositiveCMForm D)
    (hd : 0 < D) (hD : D % 24 = 23) (hsq : Squarefree D) (hR : (3 : ℤ) ∣ R.a)
    (σ : ℂ ≃+* ℂ) (z : ℍ) (h₁ : modularJ (R.point hd) = σ (modularJ z))
    (h₃ : modularJ (scalePoint 3 (by decide) (R.point hd)) =
      σ (modularJ (scalePoint 3 (by decide) z))) :
    levelThreeAnalyticT (R.point hd) = σ (levelThreeAnalyticT z) := by
  symm
  apply R.eq_levelThreeAnalyticT_of_j_pair hd hD hsq hR
    ((map_ne_zero_iff σ σ.injective).mpr (levelThreeAnalyticT_ne_zero z))
  · rw [h₁, modularJ_eq_levelThreeSourceJ]
    simp only [levelThreeSourceJ, map_div₀, map_mul, map_add, map_pow, map_ofNat]
  · rw [h₃, modularJ_scaleThree_eq_levelThreeTargetJ]
    simp only [levelThreeTargetJ, map_div₀, map_mul, map_add, map_pow, map_ofNat]

private theorem scalePoint_three_two (z : ℍ) :
    scalePoint 3 (by decide) (scalePoint 2 (by decide) z) = scalePoint 6 (by decide) z := by
  apply UpperHalfPlane.ext
  simp only [coe_scalePoint, Nat.cast_ofNat]
  ring

/-- Galois conjugation of the actual level-six eta value gives another actual
value at a level-six CM form of the same discriminant. -/
theorem LevelSixCMForm.exists_galois_image_levelSixAnalyticJ {D : ℕ} (Q : LevelSixCMForm D)
    (hd : 0 < D) (hD : D % 24 = 23) (hsq : Squarefree D) (σ : ℂ ≃+* ℂ) :
    ∃ R : LevelSixCMForm D, levelSixAnalyticJ (R.point hd) = σ (levelSixAnalyticJ (Q.point hd)) := by
  obtain ⟨R, _, h₁, hg⟩ := Q.exists_galois_image_modularJ_targets hd hD hsq σ
  have hR₃ : (3 : ℤ) ∣ R.toPositiveCMForm.a := (by decide : (3 : ℤ) ∣ 6).trans R.level
  have ht := galois_image_levelThreeAnalyticT R.toPositiveCMForm hd hD hsq hR₃ σ
    (Q.point hd) h₁ (hg 3 (by decide) (by decide))
  let S := R.toPositiveCMForm.scalePeriods 2 (by decide) ((by decide : (2 : ℤ) ∣ 6).trans R.level)
  have hS₃ : (3 : ℤ) ∣ S.a := by
    obtain ⟨k, hk⟩ := R.level
    refine ⟨k, ?_⟩
    change R.toPositiveCMForm.a = 6 * k at hk
    rw [PositiveCMForm.scalePeriods_a, hk]
    omega
  have hS : S.point hd = scalePoint 2 (by decide) (R.point hd) := by
    apply UpperHalfPlane.ext
    simpa only [coe_scalePoint, Nat.cast_ofNat, Int.cast_ofNat,
      LevelSixCMForm.point_toPositiveCMForm, S] using
      R.toPositiveCMForm.point_scalePeriods hd 2 (by decide)
        ((by decide : (2 : ℤ) ∣ 6).trans R.level)
  have h₂ : modularJ (S.point hd) = σ (modularJ (scalePoint 2 (by decide) (Q.point hd))) := by
    rw [hS]
    exact hg 2 (by decide) (by decide)
  have h₆ : modularJ (scalePoint 3 (by decide) (S.point hd)) =
      σ (modularJ (scalePoint 3 (by decide) (scalePoint 2 (by decide) (Q.point hd)))) := by
    rw [hS, scalePoint_three_two, scalePoint_three_two]
    exact hg 6 (by decide) (by decide)
  have hs := galois_image_levelThreeAnalyticT S hd hD hsq hS₃ σ _ h₂ h₆
  rw [hS] at hs
  change levelThreeAnalyticT (R.point hd) = σ (levelThreeAnalyticT (Q.point hd)) at ht
  refine ⟨R, ?_⟩
  rw [levelSixAnalyticJ_eq_levelThree_ratios, levelSixAnalyticJ_eq_levelThree_ratios, ht, hs]
  simp only [map_sub, map_add, map_div₀, map_ofNat]

/-- The complex root values separate actual extended CM orbits. -/
theorem injective_levelSixCMOrbitJ {D : ℕ} (hd : 0 < D) :
    Function.Injective (levelSixCMOrbitJ hd) := by
  rintro ⟨Q⟩ ⟨R⟩ h
  change levelSixAnalyticJ (Q.point hd) = levelSixAnalyticJ (R.point hd) at h
  exact Quotient.sound ((levelSixCMOrbitRel_iff hd Q R).mpr
    ((levelSixAnalyticJ_eq_iff_projective (R.point hd) (Q.point hd)).mp h.symm))

/-- The level-six value on an actual extended CM orbit has every Galois conjugate
on another actual extended CM orbit. -/
theorem exists_levelSixCMOrbitJ_eq_apply_ringEquiv {D : ℕ} (hd : 0 < D) (hD : D % 24 = 23)
    (hsq : Squarefree D) (σ : ℂ ≃+* ℂ) (A : LevelSixCMOrbit hd) :
    ∃ B : LevelSixCMOrbit hd, levelSixCMOrbitJ hd B = σ (levelSixCMOrbitJ hd A) := by
  refine Quotient.inductionOn A fun Q ↦ ?_
  obtain ⟨R, hR⟩ := Q.exists_galois_image_levelSixAnalyticJ hd hD hsq σ
  exact ⟨Quotient.mk _ R, hR⟩

/-- Every complex field automorphism fixes the actual extended level-six class product. -/
theorem cmLevelSixClassPolynomial_map_ringEquiv {D : ℕ} (hd : 0 < D) (hD : D % 24 = 23)
    (hsq : Squarefree D) (σ : ℂ ≃+* ℂ) :
    (cmLevelSixClassPolynomial hd).map σ.toRingHom = cmLevelSixClassPolynomial hd := by
  classical
  let : Finite (LevelSixCMOrbit hd) := finite_levelSixCMOrbit hd
  let : Fintype (LevelSixCMOrbit hd) := Fintype.ofFinite (LevelSixCMOrbit hd)
  choose f hf using exists_levelSixCMOrbitJ_eq_apply_ringEquiv hd hD hsq σ
  have hfi : Function.Injective f := by
    intro A B h
    apply injective_levelSixCMOrbitJ hd
    apply σ.injective
    rw [← hf A, ← hf B, h]
  let e := Equiv.ofBijective f ⟨hfi, Finite.injective_iff_surjective.mp hfi⟩
  simp only [cmLevelSixClassPolynomial, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_C]
  apply Fintype.prod_equiv e
  intro A
  change X - C (σ (levelSixCMOrbitJ hd A)) = X - C (levelSixCMOrbitJ hd (f A))
  rw [hf A]

/-- The actual extended level-six class product descends to an integer polynomial. -/
theorem cmLevelSixClassPolynomial_integral {D : ℕ} (hd : 0 < D) (hD : D % 24 = 23)
    (hsq : Squarefree D) :
    ∃ H : Polynomial ℤ, H.map (Int.castRingHom ℂ) = cmLevelSixClassPolynomial hd := by
  apply exists_polynomial_map_int_of_coeff
  intro n
  apply exists_int_of_isIntegral_of_ringEquiv_fixed
    (cmLevelSixClassPolynomial_coeff_isIntegral hd hD hsq n)
  intro σ
  simpa only [Polynomial.coeff_map, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe] using
    congrArg (fun p : Polynomial ℂ ↦ p.coeff n)
      (cmLevelSixClassPolynomial_map_ringEquiv hd hD hsq σ)

/-- The unique integer polynomial whose complex product is indexed by actual
extended level-six CM orbits. -/
noncomputable def cmLevelSixClassPolynomialInt {D : ℕ} (hd : 0 < D) (hD : D % 24 = 23)
    (hsq : Squarefree D) : Polynomial ℤ :=
  (cmLevelSixClassPolynomial_integral hd hD hsq).choose

/-- Extending the integer coefficients to `ℂ` recovers the genuine CM product. -/
theorem map_cmLevelSixClassPolynomialInt {D : ℕ} (hd : 0 < D) (hD : D % 24 = 23)
    (hsq : Squarefree D) :
    (cmLevelSixClassPolynomialInt hd hD hsq).map (Int.castRingHom ℂ) =
      cmLevelSixClassPolynomial hd :=
  (cmLevelSixClassPolynomial_integral hd hD hsq).choose_spec

/-- The integer level-six class polynomial is monic. -/
theorem monic_cmLevelSixClassPolynomialInt {D : ℕ} (hd : 0 < D) (hD : D % 24 = 23)
    (hsq : Squarefree D) : (cmLevelSixClassPolynomialInt hd hD hsq).Monic := by
  apply Polynomial.monic_of_injective
    (f := Int.castRingHom ℂ) (Int.cast_injective : Function.Injective (Int.castRingHom ℂ))
  rw [map_cmLevelSixClassPolynomialInt]
  exact cmLevelSixClassPolynomial_monic hd

/-- The degree of the integer level-six class polynomial is the class number. -/
theorem natDegree_cmLevelSixClassPolynomialInt {D : ℕ} (hd : 0 < D) (hD : D % 24 = 23)
    (hsq : Squarefree D) : (cmLevelSixClassPolynomialInt hd hD hsq).natDegree = cmClassNumber D := by
  rw [← (monic_cmLevelSixClassPolynomialInt hd hD hsq).natDegree_map (Int.castRingHom ℂ),
    map_cmLevelSixClassPolynomialInt]
  exact cmLevelSixClassPolynomial_natDegree hd hD hsq

end NewmanParity
