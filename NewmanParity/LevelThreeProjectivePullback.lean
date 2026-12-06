import NewmanParity.LevelThreeProjectiveField

/-!
# The invariant pulled back to the projective source field

The affine target coordinate pulls back to the homogeneous fraction `F/G`.
In the rational function field this is `(T+27)(T+243)^3/T^3`, where `T=S/Z`.
-/

open AlgebraicGeometry MvPolynomial HomogeneousLocalization CategoryTheory

namespace NewmanParity.LevelThreeProjective

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

variable (R : Type*) [CommRing R]

private theorem Z_hom : Z R ∈ grading R 1 := coordinate_homogeneous R 1
private theorem S_hom : S R ∈ grading R 1 := coordinate_homogeneous R 0

private theorem S_cube_hom : S R ^ 3 ∈ grading R 3 := by
  exact (isHomogeneous_X R (0 : Fin 2)).pow 3

private theorem G_eq_Z_mul_S_cube : denominator R = Z R * S R ^ 3 := by
  rw [denominator, mul_comm]

private def restrictToDenominator :
    Away (grading R) (Z R) →+* Away (grading R) (denominator R) :=
  awayMap (grading R) (S_cube_hom R) (G_eq_Z_mul_S_cube R)

private def sourceNumeratorPolynomial : Polynomial R :=
  (Polynomial.X + Polynomial.C 27) * (Polynomial.X + Polynomial.C 243) ^ 3

private theorem sourceNumeratorPolynomial_eq_awayFraction :
    standardChartFromPolynomial R 1 (sourceNumeratorPolynomial R) =
      Away.mk (grading R) (Z_hom R) 4 (numerator R) (numerator_homogeneous R) := by
  apply standardChartToPolynomial_injective R 1
  change standardChartToPolynomial R 1
    (standardChartEquiv R 1 (sourceNumeratorPolynomial R)) = _
  rw [standardChartToPolynomial_standardChartEquiv, standardChartToPolynomial_mk]
  unfold sourceNumeratorPolynomial numerator
  rw [map_mul, map_pow, map_add, map_add, map_mul, map_mul]
  change (Polynomial.X + Polynomial.C 27) * (Polynomial.X + Polynomial.C 243) ^ 3 =
    (dehomogenizeCoordinates R 1 (X 0) +
      dehomogenizeCoordinates R 1 (C 27) * dehomogenizeCoordinates R 1 (X 1)) *
    (dehomogenizeCoordinates R 1 (X 0) +
      dehomogenizeCoordinates R 1 (C 243) * dehomogenizeCoordinates R 1 (X 1)) ^ 3
  simp [dehomogenizeCoordinates]

private theorem standardRatio_cube :
    standardRatio R 1 0 ^ 3 = Away.mk (grading R) (Z_hom R) 3 (S R ^ 3)
      (S_cube_hom R) := by
  apply val_injective
  simp only [val_pow, standardRatio, Away.val_mk, Localization.mk_pow]
  congr 1
  exact Subtype.ext (by simp)

private theorem sourceNumerator_relation :
    affineSourceCoordinate R * restrictToDenominator R (standardRatio R 1 0) ^ 3 =
      restrictToDenominator R
        (standardChartFromPolynomial R 1 (sourceNumeratorPolynomial R)) := by
  rw [← map_pow, standardRatio_cube R, sourceNumeratorPolynomial_eq_awayFraction R]
  apply val_injective
  simp only [affineSourceCoordinate, restrictToDenominator, awayMap_mk, val_mul, Away.val_mk,
    Localization.mk_mul, pow_one]
  have hn : numerator R * (S R ^ 3 * (S R ^ 3) ^ 3) = numerator R * (S R ^ 3) ^ 4 :=
    congrArg (numerator R * ·) (pow_succ' (S R ^ 3) 3).symm
  have hd : (⟨denominator R, Submonoid.mem_powers _⟩ : Submonoid.powers (denominator R)) *
      ⟨denominator R ^ 3, ⟨3, rfl⟩⟩ = ⟨denominator R ^ 4, ⟨4, rfl⟩⟩ := by
    apply Subtype.ext
    change denominator R * denominator R ^ 3 = denominator R ^ 4
    rw [← pow_succ']
  exact congrArg₂ Localization.mk hn hd

private theorem specMap_awayToSection_awayι {a : Coordinates R} {n : ℕ}
    (ha : a ∈ grading R n) (hn : 0 < n) :
    Spec.map (Proj.awayToSection (grading R) a) ≫ Proj.awayι (grading R) a ha hn =
      (Proj.isAffineOpen_basicOpen (grading R) a ha hn).fromSpec := by
  let U := Proj.basicOpen (grading R) a
  let hU := Proj.isAffineOpen_basicOpen (grading R) a ha hn
  rw [← cancel_epi hU.isoSpec.hom]
  rw [hU.isoSpec_hom_fromSpec, ← Category.assoc, IsAffineOpen.isoSpec_hom,
    ← Proj.basicOpenToSpec, ← Proj.basicOpenIsoSpec_hom _ _ ha hn, Proj.awayι,
    Iso.hom_inv_id_assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem chartSectionsPullback (h3 : IsUnit (3 : R)) (i : Fin 2) :
    Proj.awayToSection (grading R) (X i) ≫
        (projectiveSourceMorphism R h3).appLE (Proj.basicOpen (grading R) (X i))
          (Proj.basicOpen (grading R) (sourceSubstitution R (X i)))
          (projectiveSourceMorphism_preimage_basicOpen R h3
            (coordinate_homogeneous R i) (by decide)).ge =
      CommRingCat.ofHom (homogeneousSubstitution R (coordinate_homogeneous R i)) ≫
        Proj.awayToSection (grading R) (sourceSubstitution R (X i)) := by
  let f := projectiveSourceMorphism R h3
  let a : Coordinates R := X i
  let b := sourceSubstitution R a
  let ha := coordinate_homogeneous R i
  let hb := sourceSubstitution_homogeneous R ha
  let U := Proj.basicOpen (grading R) a
  let V := Proj.basicOpen (grading R) b
  let hU := Proj.isAffineOpen_basicOpen (grading R) a ha (by decide)
  let hV := Proj.isAffineOpen_basicOpen (grading R) b hb (by decide)
  let hVU : V ≤ f ⁻¹ᵁ U :=
    (projectiveSourceMorphism_preimage_basicOpen R h3 ha (by decide)).ge
  let Aa := Proj.awayι (grading R) a ha (by decide)
  let Ab := Proj.awayι (grading R) b hb (by decide)
  let σ := CommRingCat.ofHom (homogeneousSubstitution R ha)
  let : IsOpenImmersion Aa := inferInstanceAs
    (IsOpenImmersion (Proj.awayι (grading R) a ha (by decide)))
  have hchart : Ab ≫ f = Spec.map σ ≫ Aa := projectiveSourceMorphism_chart R h3 i
  change Proj.awayToSection (grading R) a ≫ f.appLE U V hVU =
    σ ≫ Proj.awayToSection (grading R) b
  apply Spec.map_injective
  rw [Spec.map_comp, Spec.map_comp, ← cancel_mono Aa]
  calc
    (Spec.map (f.appLE U V hVU) ≫ Spec.map (Proj.awayToSection (grading R) a)) ≫ Aa =
        Spec.map (f.appLE U V hVU) ≫ hU.fromSpec := by
      rw [Category.assoc]
      exact congrArg (_ ≫ ·) (specMap_awayToSection_awayι R ha (by decide))
    _ = hV.fromSpec ≫ f := IsAffineOpen.SpecMap_appLE_fromSpec _ hU hV hVU
    _ = Spec.map (Proj.awayToSection (grading R) b) ≫ (Ab ≫ f) := by
      rw [← Category.assoc]
      exact congrArg (· ≫ f) (specMap_awayToSection_awayι R hb (by decide)).symm
    _ = (Spec.map (Proj.awayToSection (grading R) b) ≫ Spec.map σ) ≫ Aa := by
      rw [hchart, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem affinePullbackSections (h3 : IsUnit (3 : R)) :
    (projectiveSourceMorphism R h3).appLE (Proj.basicOpen (grading R) (Z R))
        (Proj.basicOpen (grading R) (denominator R))
        (by rw [projectiveSourceMorphism_preimage_basicOpen R h3 (Z_hom R) (by decide),
          sourceSubstitution_Z]) (standardChartSectionsEquiv R 1 Polynomial.X) =
      Proj.awayToSection (grading R) (denominator R) (affineSourceCoordinate R) := by
  let f := projectiveSourceMorphism R h3
  let U := Proj.basicOpen (grading R) (Z R)
  have transfer (g : Coordinates R) (hg : sourceSubstitution R (Z R) = g)
      (hd : g ∈ grading R 4) :
      f.appLE U (Proj.basicOpen (grading R) g)
          (hg ▸ (projectiveSourceMorphism_preimage_basicOpen R h3 (Z_hom R) (by decide)).ge)
          (standardChartSectionsEquiv R 1 Polynomial.X) =
        Proj.awayToSection (grading R) g (Away.mk (grading R) hd 1 (numerator R)
          (numerator_homogeneous R)) := by
    subst g
    have h := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (chartSectionsPullback R h3 1))
      (standardRatio R 1 0)
    have hX : (standardChartSectionsEquiv R 1) Polynomial.X =
        Proj.awayToSection (grading R) (Z R) (standardRatio R 1 0) := by
      change Proj.awayToSection (grading R) (Z R)
        (standardChartFromPolynomial R 1 Polynomial.X) = _
      rw [standardChartFromPolynomial_X]
      rfl
    rw [hX]
    change f.appLE U _ _ (Proj.awayToSection (grading R) (Z R) (standardRatio R 1 0)) = _ at h
    rw [h]
    apply congrArg (fun x : Away (grading R) (sourceSubstitution R (Z R)) ↦
      Proj.awayToSection (grading R) _ x)
    change homogeneousSubstitution R (Z_hom R) (standardRatio R 1 0) = _
    rw [standardRatio, homogeneousSubstitution_mk]
    apply val_injective
    simp only [Away.val_mk, sourceSubstitution_S]
  exact transfer (denominator R) (sourceSubstitution_Z R) (denominator_homogeneous R)

open LevelThreeAffine

private abbrev denominatorOpen := Proj.basicOpen (grading TwoLocal) (denominator TwoLocal)

private instance : Nonempty denominatorOpen :=
  ⟨⟨lineZeroPrime TwoLocal, (Proj.mem_basicOpen _ _ _).mpr (fun h ↦ by
    exact mul_ne_zero (pow_ne_zero 3 (MvPolynomial.X_ne_zero 0)) (MvPolynomial.X_ne_zero 1)
      (Ideal.mem_bot.mp h))⟩⟩

/-- Pullback by the actual projective morphism, followed by the germ at the generic point. -/
def projectiveGenericPullback : Polynomial TwoLocal →+* (Line TwoLocal).functionField :=
  ((Line TwoLocal).germToFunctionField denominatorOpen).hom.comp
    ((twoLocal_projectiveSourceMorphism.appLE
      (Proj.basicOpen (grading TwoLocal) (Z TwoLocal)) denominatorOpen
      (by
        unfold twoLocal_projectiveSourceMorphism
        rw [projectiveSourceMorphism_preimage_basicOpen _ _ (Z_hom _) (by decide),
          sourceSubstitution_Z])).hom.comp (standardChartSectionsEquiv TwoLocal 1).toRingHom)

private def awayDenominatorToField :
    Away (grading TwoLocal) (denominator TwoLocal) →+* (Line TwoLocal).functionField :=
  ((Line TwoLocal).germToFunctionField denominatorOpen).hom.comp
    (Proj.awayToSection (grading TwoLocal) (denominator TwoLocal)).hom

private theorem projectiveGenericPullback_X :
    projectiveGenericPullback Polynomial.X =
      awayDenominatorToField (affineSourceCoordinate TwoLocal) := by
  change (Line TwoLocal).germToFunctionField denominatorOpen
    ((projectiveSourceMorphism TwoLocal twoLocal_three_isUnit).appLE _ _ _
      (standardChartSectionsEquiv TwoLocal 1 Polynomial.X)) =
    (Line TwoLocal).germToFunctionField denominatorOpen
      (Proj.awayToSection (grading TwoLocal) (denominator TwoLocal)
        (affineSourceCoordinate TwoLocal))
  rw [affinePullbackSections]

private theorem awayDenominatorToField_restrict (p : Polynomial TwoLocal) :
    awayDenominatorToField (restrictToDenominator TwoLocal (standardChartEquiv TwoLocal 1 p)) =
      sourcePolynomialToFunctionField p := by
  let A := Line TwoLocal
  let U := Proj.basicOpen (grading TwoLocal) (Z TwoLocal)
  let V := denominatorOpen
  let z := standardChartEquiv TwoLocal 1 p
  have hVU : V ≤ U := Proj.basicOpen_mono (grading TwoLocal) _ _
    ⟨_, G_eq_Z_mul_S_cube TwoLocal⟩
  have h := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
    (Proj.awayMap_awayToSection (grading TwoLocal) (f := Z TwoLocal) (S_cube_hom TwoLocal)
      (G_eq_Z_mul_S_cube TwoLocal))) z
  change Proj.awayToSection (grading TwoLocal) (denominator TwoLocal)
      (restrictToDenominator TwoLocal z) =
    A.presheaf.map (homOfLE hVU).op (Proj.awayToSection (grading TwoLocal) (Z TwoLocal) z) at h
  change A.germToFunctionField V
      (Proj.awayToSection (grading TwoLocal) (denominator TwoLocal)
        (restrictToDenominator TwoLocal z)) =
    A.germToFunctionField U (Proj.awayToSection (grading TwoLocal) (Z TwoLocal) z)
  rw [h]
  exact A.presheaf.germ_res_apply (homOfLE hVU) (genericPoint A) _
    (Proj.awayToSection (grading TwoLocal) (Z TwoLocal) z)

/-- The affine coordinate of the target pulls back to the level-three source rational formula
in the actual projective function field. -/
theorem projectiveFunctionFieldEquiv_pullback_j :
    projectiveFunctionFieldEquiv (projectiveGenericPullback Polynomial.X) =
      (RatFunc.X + 27) * (RatFunc.X + 243) ^ 3 / (RatFunc.X : RatFunc ℚ) ^ 3 := by
  have ht : standardChartEquiv TwoLocal 1 Polynomial.X = standardRatio TwoLocal 1 0 := by
    rw [standardChartEquiv_apply, standardChartFromPolynomial_X]
    rfl
  have h := congrArg (fun a ↦ projectiveFunctionFieldEquiv (awayDenominatorToField a))
    (sourceNumerator_relation TwoLocal)
  simp only [map_mul, map_pow] at h
  rw [← projectiveGenericPullback_X, ← ht, awayDenominatorToField_restrict,
    projectiveFunctionFieldEquiv_sourceCoordinate,
    ← standardChartEquiv_apply, awayDenominatorToField_restrict,
    projectiveFunctionFieldEquiv_sourcePolynomial, sourceNumeratorPolynomial,
    map_mul, map_pow, map_add, map_add, polynomialToRatFunc_X, polynomialToRatFunc_C,
    polynomialToRatFunc_C, map_ofNat, map_ofNat, map_ofNat, map_ofNat] at h
  exact (eq_div_iff (pow_ne_zero _ RatFunc.X_ne_zero)).mpr h

/-- The complete affine-coordinate ring map agrees with the explicit rational-function map. -/
theorem projectiveFunctionFieldEquiv_pullback :
    projectiveFunctionFieldEquiv.toRingHom.comp projectiveGenericPullback =
      sourceLineToRatFunc := by
  let f := projectiveFunctionFieldEquiv.toRingHom.comp projectiveGenericPullback
  change f = sourceLineToRatFunc
  apply Polynomial.ringHom_ext
  · intro a
    have h : f.comp Polynomial.C = sourceLineToRatFunc.comp Polynomial.C := by
      apply IsLocalization.ringHom_ext twoPrime.primeCompl
      exact Subsingleton.elim _ _
    exact DFunLike.congr_fun h a
  · exact projectiveFunctionFieldEquiv_pullback_j.trans sourceLineToRatFunc_X.symm

theorem projectiveGenericPullback_injective : Function.Injective projectiveGenericPullback := by
  apply Function.Injective.of_comp (f := projectiveFunctionFieldEquiv)
  change Function.Injective (projectiveFunctionFieldEquiv.toRingHom.comp projectiveGenericPullback)
  rw [projectiveFunctionFieldEquiv_pullback]
  exact sourceLineToRatFunc_injective

/-- The pullback of the target rational field into the actual projective source field. -/
def projectiveGenericFieldPullback :
    FractionRing (Polynomial TwoLocal) →+* (Line TwoLocal).functionField :=
  IsFractionRing.lift projectiveGenericPullback_injective

/-- The projective pullback realizes the explicit extension obtained from the source formula. -/
theorem projectiveFunctionFieldEquiv_fieldPullback :
    projectiveFunctionFieldEquiv.toRingHom.comp projectiveGenericFieldPullback =
      sourceFunctionFieldEmbedding := by
  apply IsFractionRing.injective_comp_algebraMap (A := Polynomial TwoLocal)
  apply RingHom.ext
  intro p
  change projectiveFunctionFieldEquiv
    (projectiveGenericFieldPullback (algebraMap (Polynomial TwoLocal) _ p)) =
    sourceFunctionFieldEmbedding (algebraMap (Polynomial TwoLocal) _ p)
  rw [projectiveGenericFieldPullback, IsFractionRing.lift_algebraMap,
    sourceFunctionFieldEmbedding_algebraMap]
  exact DFunLike.congr_fun projectiveFunctionFieldEquiv_pullback p

end

end NewmanParity.LevelThreeProjective
