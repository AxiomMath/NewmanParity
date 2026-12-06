import NewmanParity.LevelThreeProjectiveNormal
import Mathlib.AlgebraicGeometry.Normalization
import Mathlib.AlgebraicGeometry.Stalk

/-!
# Projective normalization in the function field

The source morphism is the normalization of the target in the generic field
of the source. The comparison on affine opens is the integral-closure
calculation in the actual stalk at the generic point.
-/

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace NewmanParity.LevelThreeProjective

noncomputable section

/-- The spectrum of the function field of an integral scheme. -/
abbrev genericSpec (X : Scheme) [IsIntegral X] : Scheme := Spec X.functionField

/-- The morphism from the spectrum of an integral scheme's function field. -/
def genericPointMorphism (X : Scheme) [IsIntegral X] : genericSpec X ⟶ X :=
  X.fromSpecStalk (genericPoint X)

private theorem genericPointMorphism_apply (X : Scheme) [IsIntegral X] (x : genericSpec X) :
    genericPointMorphism X x = genericPoint X := by
  let : Subsingleton (genericSpec X) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum X.functionField))
  rw [Subsingleton.elim x (IsLocalRing.closedPoint X.functionField), genericPointMorphism,
    Scheme.fromSpecStalk_closedPoint]

private theorem genericPoint_mem_open (X : Scheme) [IsIntegral X]
    (V : X.Opens) [Nonempty V] : genericPoint X ∈ V :=
  ((genericPoint_spec X).mem_open_set_iff V.isOpen).mpr
    (by simpa using (inferInstance : Nonempty V))

private theorem genericPointMorphism_preimage (X : Scheme) [IsIntegral X]
    (V : X.Opens) [Nonempty V] : genericPointMorphism X ⁻¹ᵁ V = ⊤ := by
  apply top_le_iff.mp
  intro x _
  change genericPointMorphism X x ∈ V
  rw [genericPointMorphism_apply]
  exact genericPoint_mem_open X V

private def genericSectionsIso (X : Scheme) [IsIntegral X] (W : (genericSpec X).Opens)
    (hW : W = ⊤) : Γ(genericSpec X, W) ≅ X.functionField :=
  (genericSpec X).presheaf.mapIso (eqToIso hW.symm).op ≪≫ Scheme.ΓSpecIso _

set_option backward.isDefEq.respectTransparency false in
private theorem genericPointMorphism_appLE (X : Scheme) [IsIntegral X]
    (V : X.Opens) [Nonempty V] (W : (genericSpec X).Opens) (hW : W = ⊤)
    (hVW : W ≤ genericPointMorphism X ⁻¹ᵁ V) :
    (genericPointMorphism X).appLE V W hVW ≫ (genericSectionsIso X W hW).hom =
      X.germToFunctionField V := by
  simp only [genericSectionsIso, Iso.trans_hom, Functor.mapIso_hom, Iso.op_hom]
  rw [← Category.assoc, Scheme.Hom.appLE_map]
  have h := Scheme.fromSpecStalk_app (genericPoint_mem_open X V)
  change (genericPointMorphism X).app V = _ at h
  rw [Scheme.Hom.app_eq_appLE] at h
  rw [← Scheme.Hom.appLE_map (genericPointMorphism X)
    (V := genericPointMorphism X ⁻¹ᵁ V)
    (i := (eqToHom (genericPointMorphism_preimage X V).symm).op) le_rfl, h]
  simp only [Category.assoc]
  rw [← Functor.map_comp_assoc]
  have he : (homOfLE (show genericPointMorphism X ⁻¹ᵁ V ≤ ⊤ from le_top)).op ≫
    (eqToHom (genericPointMorphism_preimage X V).symm).op = 𝟙 _ := Subsingleton.elim _ _
  rw [he, CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id, Category.comp_id]

section Normalization

variable {X Y : Scheme} [IsIntegral X] (f : X ⟶ Y) [IsIntegralHom f]

/-- Compose a scheme map with the inclusion of the generic point of its integral source. -/
def genericOver : genericSpec X ⟶ Y := genericPointMorphism X ≫ f

instance : QuasiCompact (genericOver f) := by
  rw [quasiCompact_iff_forall_isAffineOpen]
  intro U _
  let : Subsingleton (genericSpec X) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum X.functionField))
  exact (Set.toFinite _).isCompact

instance : QuasiSeparated (genericOver f) :=
  QuasiSeparated.of_quasiSeparatedSpace _

/-- The natural comparison of the normalization in the generic field with the integral source. -/
def genericNormalizationComparison : (genericOver f).normalization ⟶ X :=
  (genericOver f).normalizationDesc (genericPointMorphism X) f rfl

/-- The comparison commutes with the structure morphism of the source. -/
theorem genericNormalizationComparison_comp :
    genericNormalizationComparison f ≫ f = (genericOver f).fromNormalization :=
  (genericOver f).normalizationDesc_comp _ _ rfl

private theorem toNormalization_genericNormalizationComparison :
    (genericOver f).toNormalization ≫ genericNormalizationComparison f = genericPointMorphism X :=
  (genericOver f).toNormalization_normalizationDesc _ _ rfl

instance : IsAffineHom (genericNormalizationComparison f) := by
  apply MorphismProperty.of_postcomp (W := @IsAffineHom) (W' := @IsSeparated) _ f
  · infer_instance
  · rw [genericNormalizationComparison_comp]
    infer_instance

set_option backward.isDefEq.respectTransparency false in
private theorem comparison_preimage (U : Y.Opens) :
    genericNormalizationComparison f ⁻¹ᵁ f ⁻¹ᵁ U = (genericOver f).fromNormalization ⁻¹ᵁ U := by
  rw [← Scheme.Hom.comp_preimage, genericNormalizationComparison_comp]

omit [IsIntegralHom f] in
private theorem genericOver_preimage (U : Y.Opens) [Nonempty (f ⁻¹ᵁ U)] :
    genericOver f ⁻¹ᵁ U = ⊤ := by
  rw [genericOver, Scheme.Hom.comp_preimage, genericPointMorphism_preimage]

private theorem appLE_congrHom {S T : Scheme} {a b : S ⟶ T} (h : a = b)
    {U : T.Opens} {V : S.Opens} (ha : V ≤ a ⁻¹ᵁ U) (hb : V ≤ b ⁻¹ᵁ U) :
    a.appLE U V ha = b.appLE U V hb := by
  subst b
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_comparison_app (U : Y.Opens) (hU : IsAffineOpen U)
    [Nonempty (f ⁻¹ᵁ U)] (hB : IsIntegrallyClosed Γ(X, f ⁻¹ᵁ U)) :
    IsIso ((genericNormalizationComparison f).app (f ⁻¹ᵁ U)) := by
  let g := genericOver f
  let δ := genericNormalizationComparison f
  let V := f ⁻¹ᵁ U
  let W := g.fromNormalization ⁻¹ᵁ U
  let V₀ := g ⁻¹ᵁ U
  have hV₀ : V₀ ≤ genericPointMorphism X ⁻¹ᵁ V := by
    change (genericPointMorphism X ≫ f) ⁻¹ᵁ U ≤ genericPointMorphism X ⁻¹ᵁ f ⁻¹ᵁ U
    rw [Scheme.Hom.comp_preimage]
  let κ := δ.appLE V W (comparison_preimage f U).ge
  let e := genericSectionsIso X V₀ (genericOver_preimage f U)
  let A : CommRingCat := Γ(Y, U)
  let B : CommRingCat := Γ(X, V)
  let C : CommRingCat := Γ(genericSpec X, V₀)
  let K : CommRingCat := X.functionField
  let : Algebra A B := (f.app U).hom.toAlgebra
  let : Algebra A C := (g.app U).hom.toAlgebra
  let : Algebra B C := ((genericPointMorphism X).appLE V V₀ hV₀).hom.toAlgebra
  let : IsFractionRing B K := functionField_isFractionRing_of_isAffineOpen X V (hU.preimage f)
  let ι : CommRingCat.of (integralClosure A C) ⟶ C :=
    CommRingCat.ofHom (integralClosure A C).val.toRingHom
  let c := g.normalizationObjIso hU
  have hcomp : κ ≫ c.hom ≫ ι ≫ e.hom = X.germToFunctionField V := by
    rw [← Category.assoc c.hom, Scheme.Hom.normalizationObjIso_hom_val,
      ← Category.assoc κ, Scheme.Hom.appLE_comp_appLE,
      appLE_congrHom (toNormalization_genericNormalizationComparison f) _ hV₀]
    exact genericPointMorphism_appLE X V V₀ (genericOver_preimage f U) hV₀
  have htower : IsScalarTower A B C := by
    apply IsScalarTower.of_algebraMap_eq'
    simp only [RingHom.algebraMap_toAlgebra, ← CommRingCat.hom_comp, Scheme.Hom.app_eq_appLE]
    rw [Scheme.Hom.appLE_comp_appLE]
    rfl
  let eₐ : C ≃ₐ[B] K := AlgEquiv.ofCommutes e.commRingCatIsoToRingEquiv (fun b ↦ by
    change ((genericPointMorphism X).appLE V V₀ hV₀ ≫ e.hom) b =
      X.germToFunctionField V b
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
      (genericPointMorphism_appLE X V V₀ (genericOver_preimage f U) hV₀)) b)
  have hκ : IsIso κ := by
    apply (ConcreteCategory.isIso_iff_bijective κ).mpr
    constructor
    · intro a b hab
      apply X.germToFunctionField_injective V
      rw [← hcomp]
      simpa only [CommRingCat.comp_apply] using congrArg (fun z ↦ (c.hom ≫ ι ≫ e.hom) z) hab
    · intro x
      let y : integralClosure A C := c.hom x
      have hInt : IsIntegral B (y : C) := y.property.tower_top
      have hInt' : IsIntegral B (eₐ (y : C)) := hInt.map eₐ.toAlgHom
      obtain ⟨b, hb⟩ := (isIntegrallyClosed_iff K).mp hB hInt'
      refine ⟨b, ?_⟩
      apply (ConcreteCategory.bijective_of_isIso c.hom).injective
      apply Subtype.ext
      apply (ConcreteCategory.bijective_of_isIso e.hom).injective
      change (κ ≫ c.hom ≫ ι ≫ e.hom) b = eₐ (y : C)
      rw [hcomp]
      exact hb
  have hk : δ.app V ≫ (g.normalization.presheaf.map
      (eqToHom (comparison_preimage f U).symm).op) = κ := by
    rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_map]
  exact (isIso_comp_right_iff _ _).mp (hk ▸ hκ)

/-- A finite map from the normal projective line realizes normalization in its function field. -/
theorem isIso_projectiveNormalizationComparison {R : Type*} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] (h3 : IsUnit (3 : R)) :
    letI := isFinite_projectiveSourceMorphism R h3
    IsIso (genericNormalizationComparison (projectiveSourceMorphism R h3)) := by
  let f := projectiveSourceMorphism R h3
  let : IsFinite f := isFinite_projectiveSourceMorphism R h3
  change IsIso (genericNormalizationComparison f)
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := .isomorphisms _)
  intro x
  obtain ⟨_, ⟨U, hU, rfl⟩, hx, -⟩ := (Line R).isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (f x)) isOpen_univ
  let V := f ⁻¹ᵁ U
  let : Nonempty V := ⟨⟨x, hx⟩⟩
  have hV := hU.preimage f
  refine ⟨V, hx, (isIso_morphismRestrict_iff_isIso_app _ hV).mpr ?_⟩
  exact isIso_comparison_app f U hU (isIntegrallyClosed_line_affineSections R V hV)

/-- The projective source is the normalization in its function field. -/
def projectiveNormalizationIso {R : Type*} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] (h3 : IsUnit (3 : R)) :
    letI := isFinite_projectiveSourceMorphism R h3
    (genericOver (projectiveSourceMorphism R h3)).normalization ≅ Line R := by
  let : IsFinite (projectiveSourceMorphism R h3) := isFinite_projectiveSourceMorphism R h3
  let := isIso_projectiveNormalizationComparison h3
  exact asIso (genericNormalizationComparison (projectiveSourceMorphism R h3))

/-- The projective normalization isomorphism identifies the actual finite map to the target. -/
theorem projectiveNormalizationIso_hom_comp {R : Type*} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] (h3 : IsUnit (3 : R)) :
    letI := isFinite_projectiveSourceMorphism R h3
    (projectiveNormalizationIso h3).hom ≫ projectiveSourceMorphism R h3 =
      (genericOver (projectiveSourceMorphism R h3)).fromNormalization := by
  let : IsFinite (projectiveSourceMorphism R h3) := isFinite_projectiveSourceMorphism R h3
  exact genericNormalizationComparison_comp (projectiveSourceMorphism R h3)

end Normalization

end

end NewmanParity.LevelThreeProjective
