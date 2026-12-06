import NewmanParity.LevelThreeProjectiveCharts
import NewmanParity.LevelThreeAffineNormalization
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
import Mathlib.AlgebraicGeometry.Pullbacks

/-!
# Coefficient change of the projective-line model

A coefficient map acts on each homogeneous coordinate chart by the ordinary
map of one-variable polynomial rings. In particular the characteristic-two
projective line is the scheme-theoretic closed fibre over the local base.
The closed-fibre source map is given by the reduced quartics, and the
coordinate swap gives the characteristic-two target map.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomogeneousLocalization MvPolynomial

namespace NewmanParity.LevelThreeProjective

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

variable {R A : Type} [CommRing R] [CommRing A] (f : R →+* A)

private def gradedCoefficientMap : grading R →+*ᵍ grading A where
  __ := MvPolynomial.map f
  map_mem := fun h ↦ IsHomogeneous.map h f

@[simp] private theorem gradedCoefficientMap_apply (p : Coordinates R) :
    gradedCoefficientMap f p = MvPolynomial.map f p := rfl

private theorem irrelevant_le_of_coordinates {T : Type} [CommRing T]
    {I : HomogeneousIdeal (grading T)} (h : ∀ i : Fin 2, X i ∈ I.toIdeal) :
    HomogeneousIdeal.irrelevant (grading T) ≤ I := by
  rw [HomogeneousIdeal.irrelevant_le]
  intro n hn p hp
  change p ∈ I.toIdeal
  have hspan : Ideal.span (Set.range (X : Fin 2 → Coordinates T)) ≤ I.toIdeal := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact h i
  apply hspan
  refine (Ideal.pow_le_self (by omega : n ≠ 0)) ?_
  rw [Ideal.mem_span_pow_iff_exists_isHomogeneous]
  refine ⟨MvPolynomial.map C p, IsHomogeneous.map hp C, ?_⟩
  change MvPolynomial.eval₂ (RingHom.id _) X (MvPolynomial.map C p) = p
  rw [MvPolynomial.eval₂_map, RingHom.id_comp, MvPolynomial.eval₂_eta]

private theorem irrelevant_le_map_coefficients :
    HomogeneousIdeal.irrelevant (grading A) ≤
      (HomogeneousIdeal.irrelevant (grading R)).map (gradedCoefficientMap f) := by
  apply irrelevant_le_of_coordinates
  intro i
  rw [show (X i : Coordinates A) = gradedCoefficientMap f (X i) by simp]
  exact Ideal.mem_map_of_mem (gradedCoefficientMap f).toRingHom
    (HomogeneousIdeal.mem_irrelevant_of_mem (grading R) (by decide : 0 < (1 : ℕ))
      (coordinate_homogeneous R i))

/-- Coefficient reduction on the projective line. -/
def lineCoefficientMap : Line A ⟶ Line R :=
  Proj.map (gradedCoefficientMap f) (irrelevant_le_map_coefficients f)

/-- The structural map to the spectrum of the coefficient ring. -/
def lineToBase (R : Type) [CommRing R] : Line R ⟶ Spec (CommRingCat.of R) :=
  Proj.toSpecZero (grading R) ≫ Spec.map (CommRingCat.ofHom (constantCoefficients R))

private abbrev chartRing (R : Type) [CommRing R] := CommRingCat.of (Polynomial R)

private def chartInclusion (R : Type) [CommRing R] (i : Fin 2) :
    Spec (chartRing R) ⟶ Line R :=
  Spec.map (CommRingCat.ofHom (standardChartEquiv R i).symm.toRingHom) ≫
    Proj.awayι (grading R) (X i) (coordinate_homogeneous R i) (by decide)

private theorem chartInclusion_base (R : Type) [CommRing R] (i : Fin 2) :
    chartInclusion R i ≫ lineToBase R = Spec.map (CommRingCat.ofHom Polynomial.C) := by
  rw [chartInclusion, lineToBase, Category.assoc, Proj.awayι_toSpecZero_assoc,
    ← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  change (standardChartEquiv R i).symm
    (fromZeroRingHom (grading R) (Submonoid.powers (X i)) (constantCoefficients R a)) =
      Polynomial.C a
  apply (standardChartEquiv R i).injective
  rw [RingEquiv.apply_symm_apply, standardChartEquiv_apply, standardChartFromPolynomial_C]

private theorem coefficientMap_X (i : Fin 2) : gradedCoefficientMap f (X i) = X i := by simp

private theorem coefficientMap_preimage (a : Coordinates R) :
    lineCoefficientMap f ⁻¹ᵁ Proj.basicOpen (grading R) a =
      Proj.basicOpen (grading A) (MvPolynomial.map f a) :=
  Proj.map_preimage_basicOpen _ _ _

private theorem coefficientMap_powers {x : Coordinates R} {y : Coordinates A}
    (h : MvPolynomial.map f x = y) :
    Submonoid.powers x ≤ (Submonoid.powers y).comap (gradedCoefficientMap f) := by
  rintro _ ⟨n, rfl⟩
  exact ⟨n, by rw [map_pow, gradedCoefficientMap_apply, h]⟩

private def awayCoefficientHom {x : Coordinates R} {y : Coordinates A}
    (h : MvPolynomial.map f x = y) : Away (grading R) x →+* Away (grading A) y :=
  HomogeneousLocalization.map (gradedCoefficientMap f) (coefficientMap_powers f h)

private theorem awayCoefficientHom_mk {x : Coordinates R} {y : Coordinates A}
    (h : MvPolynomial.map f x = y) {d : ℕ} (hx : x ∈ grading R d) (hy : y ∈ grading A d)
    (n : ℕ) (p : Coordinates R) (hp : p ∈ grading R (n • d)) :
    awayCoefficientHom f h (Away.mk _ hx n p hp) =
      Away.mk _ hy n (MvPolynomial.map f p) (IsHomogeneous.map hp f) := by
  simp only [awayCoefficientHom, Away.mk, HomogeneousLocalization.map_mk]
  congr 1
  ext : 1
  · rfl
  · rfl
  · change gradedCoefficientMap f (x ^ n) = _
    rw [map_pow, gradedCoefficientMap_apply, h]

private def chartCoefficientHom (i : Fin 2) : Away (grading R) (X i) →+* Away (grading A) (X i) :=
  awayCoefficientHom f (coefficientMap_X f i)

private theorem chartCoefficientHom_mk (i : Fin 2) (n : ℕ) (p : Coordinates R)
    (hp : p.IsHomogeneous (n • 1)) :
    chartCoefficientHom f i (Away.mk _ (coordinate_homogeneous R i) n p hp) =
      Away.mk _ (coordinate_homogeneous A i) n (MvPolynomial.map f p) (IsHomogeneous.map hp f) :=
  awayCoefficientHom_mk f (coefficientMap_X f i) _ _ _ _ hp

private theorem chartCoefficientHom_fromPolynomial (i : Fin 2) :
    (chartCoefficientHom f i).comp (standardChartFromPolynomial R i) =
      (standardChartFromPolynomial A i).comp (Polynomial.mapRingHom f) := by
  apply Polynomial.ringHom_ext
  · intro a
    change chartCoefficientHom f i (standardChartFromPolynomial R i (Polynomial.C a)) =
      standardChartFromPolynomial A i ((Polynomial.C a).map f)
    rw [standardChartFromPolynomial_C, Polynomial.map_C, standardChartFromPolynomial_C]
    change chartCoefficientHom f i
      (Away.mk _ (coordinate_homogeneous R i) 0 (C a) (isHomogeneous_C _ _)) =
      Away.mk _ (coordinate_homogeneous A i) 0 (C (f a)) (isHomogeneous_C _ _)
    have h := chartCoefficientHom_mk f i 0 (C a) (isHomogeneous_C _ _)
    simpa only [MvPolynomial.map_C] using h
  · change chartCoefficientHom f i (standardChartFromPolynomial R i Polynomial.X) =
      standardChartFromPolynomial A i (Polynomial.X.map f)
    rw [Polynomial.map_X, standardChartFromPolynomial_X, standardChartFromPolynomial_X,
      standardRatio, standardRatio]
    have h := chartCoefficientHom_mk f i 1 (X (1 - i))
      (show IsHomogeneous (X (1 - i) : Coordinates R) (1 • 1) from
        isHomogeneous_X R (1 - i))
    simpa only [MvPolynomial.map_X] using h

private theorem awayι_coefficientMap_aux {x : Coordinates R} {y : Coordinates A}
    (h : MvPolynomial.map f x = y) {d : ℕ} (hd : 0 < d)
    (hx : x ∈ grading R d) (hy : y ∈ grading A d) :
    Proj.awayι (grading A) y hy hd ≫ lineCoefficientMap f =
      Spec.map (CommRingCat.ofHom (awayCoefficientHom f h)) ≫
        Proj.awayι (grading R) x hx hd := by
  subst y
  exact Proj.awayι_comp_map (gradedCoefficientMap f) (irrelevant_le_map_coefficients f) hd x hx

private theorem awayι_coefficientMap (i : Fin 2) :
    Proj.awayι (grading A) (X i) (coordinate_homogeneous A i) (by decide) ≫
        lineCoefficientMap f =
      Spec.map (CommRingCat.ofHom (chartCoefficientHom f i)) ≫
        Proj.awayι (grading R) (X i) (coordinate_homogeneous R i) (by decide) :=
  awayι_coefficientMap_aux f (coefficientMap_X f i) (by decide)
    (coordinate_homogeneous R i) (coordinate_homogeneous A i)

private def chartMap : Spec (chartRing A) ⟶ Spec (chartRing R) :=
  Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom f))

private theorem chartInclusion_coefficientMap (i : Fin 2) :
    chartInclusion A i ≫ lineCoefficientMap f = chartMap f ≫ chartInclusion R i := by
  rw [chartInclusion, chartInclusion, chartMap, Category.assoc, awayι_coefficientMap,
    ← Category.assoc, ← Spec.map_comp, ← Category.assoc, ← Spec.map_comp]
  congr 1
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro p
  obtain ⟨q, rfl⟩ := (standardChartEquiv R i).surjective p
  change (standardChartEquiv A i).symm (chartCoefficientHom f i (standardChartEquiv R i q)) =
    ((standardChartEquiv R i).symm (standardChartEquiv R i q)).map f
  rw [RingEquiv.symm_apply_apply]
  apply (standardChartEquiv A i).injective
  rw [RingEquiv.apply_symm_apply, standardChartEquiv_apply, standardChartEquiv_apply]
  exact DFunLike.congr_fun (chartCoefficientHom_fromPolynomial f i) q

private instance isOpenImmersion_chartInclusion (R : Type) [CommRing R] (i : Fin 2) :
    IsOpenImmersion (chartInclusion R i) := by
  unfold chartInclusion
  have : IsIso (Spec.map (CommRingCat.ofHom (standardChartEquiv R i).symm.toRingHom)) := by
    change IsIso (Scheme.Spec.map (RingEquiv.toCommRingCatIso
      (standardChartEquiv R i).symm).hom.op)
    infer_instance
  infer_instance

private theorem chartInclusion_opensRange (R : Type) [CommRing R] (i : Fin 2) :
    (chartInclusion R i).opensRange = Proj.basicOpen (grading R) (X i) := by
  have : IsIso (Spec.map (CommRingCat.ofHom (standardChartEquiv R i).symm.toRingHom)) := by
    change IsIso (Scheme.Spec.map (RingEquiv.toCommRingCatIso
      (standardChartEquiv R i).symm).hom.op)
    infer_instance
  change (Spec.map (CommRingCat.ofHom (standardChartEquiv R i).symm.toRingHom) ≫
    Proj.awayι (grading R) (X i) (coordinate_homogeneous R i) (by decide)).opensRange = _
  rw [Scheme.Hom.opensRange_comp_of_isIso, Proj.opensRange_awayι]

private theorem exists_standardChart (R : Type) [CommRing R] (x : Line R) :
    ∃ i, x ∈ (chartInclusion R i).opensRange := by
  have hx : x ∈ ⨆ i : Fin 2, Proj.basicOpen (grading R) (X i) := by
    rw [standardCharts_cover]
    trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  exact ⟨i, (chartInclusion_opensRange R i).symm ▸ hi⟩

private def standardAffineCover (R : Type) [CommRing R] : (Line R).AffineOpenCover where
  I₀ := Fin 2
  X _ := chartRing R
  f := chartInclusion R
  map_prop _ := inferInstance
  idx x := (exists_standardChart R x).choose
  covers x := (exists_standardChart R x).choose_spec

private theorem isPullback_chartInclusion (i : Fin 2) :
    IsPullback (chartMap f) (chartInclusion A i) (chartInclusion R i) (lineCoefficientMap f) := by
  apply IsOpenImmersion.isPullback _ _ _ _ (chartInclusion_coefficientMap f i)
  rw [chartInclusion_opensRange, chartInclusion_opensRange, coefficientMap_preimage,
    MvPolynomial.map_X]

private theorem polynomial_isPushout :
    IsPushout (CommRingCat.ofHom (Polynomial.C : R →+* Polynomial R)) (CommRingCat.ofHom f)
      (CommRingCat.ofHom (Polynomial.mapRingHom f))
      (CommRingCat.ofHom (Polynomial.C : A →+* Polynomial A)) := by
  apply IsPushout.mk'
  · apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    exact Polynomial.map_C f
  · intro T g h hg hh
    apply CommRingCat.hom_ext
    apply Polynomial.ringHom_ext
    · intro a
      exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hh) a
    · have hX := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hg) Polynomial.X
      change g.hom (Polynomial.X.map f) = h.hom (Polynomial.X.map f) at hX
      simpa only [Polynomial.map_X] using hX
  · intro T g h hgh
    let e : Polynomial A →+* T := Polynomial.eval₂RingHom h.hom (g.hom Polynomial.X)
    refine ⟨CommRingCat.ofHom e, ?_, ?_⟩
    · apply CommRingCat.hom_ext
      apply Polynomial.ringHom_ext
      · intro a
        change e ((Polynomial.C a).map f) = g.hom (Polynomial.C a)
        rw [Polynomial.map_C]
        exact (Polynomial.eval₂_C h.hom (g.hom Polynomial.X)).trans
          (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hgh) a).symm
      · change e (Polynomial.X.map f) = g.hom Polynomial.X
        rw [Polynomial.map_X]
        exact Polynomial.eval₂_X _ _
    · apply CommRingCat.hom_ext
      apply RingHom.ext
      intro a
      exact Polynomial.eval₂_C _ _

private theorem isPullback_polynomial_chart (i : Fin 2) :
    IsPullback (chartMap f) (chartInclusion A i ≫ lineToBase A)
      (chartInclusion R i ≫ lineToBase R) (Spec.map (CommRingCat.ofHom f)) := by
  rw [chartInclusion_base, chartInclusion_base, chartMap]
  exact isPullback_SpecMap_of_isPushout _ _ _ _ (polynomial_isPushout f)

/-- The polynomial chart descriptions identify coefficient change with scheme base change. -/
theorem isPullback_lineCoefficientMap :
    IsPullback (lineCoefficientMap f) (lineToBase A) (lineToBase R)
      (Spec.map (CommRingCat.ofHom f)) := by
  apply Scheme.isPullback_of_openCover _ _ _ _ (standardAffineCover R).openCover
  intro i
  let e := (isPullback_chartInclusion f i).flip.isoPullback
  refine (isPullback_polynomial_chart f i).of_iso e (.refl _) (.refl _) (.refl _) ?_ ?_ ?_ ?_
  · change chartMap f ≫ 𝟙 _ = e.hom ≫ pullback.snd _ _
    rw [Category.comp_id, IsPullback.isoPullback_hom_snd]
  · change (chartInclusion A i ≫ lineToBase A) ≫ 𝟙 _ =
      e.hom ≫ pullback.fst _ _ ≫ lineToBase A
    rw [Category.comp_id, IsPullback.isoPullback_hom_fst_assoc]
  · change chartInclusion R i ≫ lineToBase R = 𝟙 _ ≫ chartInclusion R i ≫ lineToBase R
    rw [Category.id_comp]
  · simp

private theorem sourceSubstitution_map (p : Coordinates R) :
    MvPolynomial.map f (sourceSubstitution R p) =
      sourceSubstitution A (MvPolynomial.map f p) := by
  have h : (MvPolynomial.map f).comp (sourceSubstitution R) =
      (sourceSubstitution A).comp (MvPolynomial.map f) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [sourceSubstitution]
    · intro i
      fin_cases i
      · change MvPolynomial.map f (sourceSubstitution R (S R)) =
          sourceSubstitution A (MvPolynomial.map f (S R))
        simp [numerator, map_ofNat]
      · change MvPolynomial.map f (sourceSubstitution R (Z R)) =
          sourceSubstitution A (MvPolynomial.map f (Z R))
        simp [denominator]
  exact DFunLike.congr_fun h p

private theorem homogeneousSubstitution_coefficientMap {x : Coordinates R} {y : Coordinates A}
    (h : MvPolynomial.map f x = y) {d : ℕ} (hx : x ∈ grading R d) (hy : y ∈ grading A d) :
    (awayCoefficientHom f ((sourceSubstitution_map f x).trans
      (congrArg (sourceSubstitution A) h))).comp (homogeneousSubstitution R hx) =
      (homogeneousSubstitution A hy).comp (awayCoefficientHom f h) := by
  apply RingHom.ext
  intro p
  obtain ⟨n, p, hp, rfl⟩ := Away.mk_surjective _ hx p
  have hp' : sourceSubstitution R p ∈ grading R (n • (4 * d)) := by
    simpa only [nsmul_eq_mul, mul_left_comm] using sourceSubstitution_homogeneous R hp
  rw [RingHom.comp_apply, RingHom.comp_apply, homogeneousSubstitution_mk,
    awayCoefficientHom_mk f ((sourceSubstitution_map f x).trans
      (congrArg (sourceSubstitution A) h)) (sourceSubstitution_homogeneous R hx)
      (sourceSubstitution_homogeneous A hy) n (sourceSubstitution R p) hp',
    awayCoefficientHom_mk f h hx hy n p hp,
    homogeneousSubstitution_mk A hy n (MvPolynomial.map f p) (IsHomogeneous.map hp f)]
  apply val_injective
  simp only [Away.val_mk, sourceSubstitution_map]

set_option backward.isDefEq.respectTransparency false in
/-- Homogeneous quartic substitution commutes with arbitrary coefficient change. -/
theorem projectiveSourceMorphism_coefficientMap (h₃R : IsUnit (3 : R)) (h₃A : IsUnit (3 : A)) :
    projectiveSourceMorphism A h₃A ≫ lineCoefficientMap f =
      lineCoefficientMap f ≫ projectiveSourceMorphism R h₃R := by
  apply (sourceAffineCover A h₃A).openCover.hom_ext
  intro i
  change Fin 2 at i
  let hx := coordinate_homogeneous R i
  let hy := coordinate_homogeneous A i
  let h : MvPolynomial.map f (X i : Coordinates R) = (X i : Coordinates A) :=
    coefficientMap_X f i
  let hs := (sourceSubstitution_map f (X i)).trans (congrArg (sourceSubstitution A) h)
  change (sourceAffineCover A h₃A).f i ≫
      (projectiveSourceMorphism A h₃A ≫ lineCoefficientMap f) =
    (sourceAffineCover A h₃A).f i ≫ (lineCoefficientMap f ≫ projectiveSourceMorphism R h₃R)
  rw [← Category.assoc, projectiveSourceMorphism_chart, ← Category.assoc]
  rw [show (sourceAffineCover A h₃A).f i ≫ lineCoefficientMap f =
      Spec.map (CommRingCat.ofHom (awayCoefficientHom f hs)) ≫
        (sourceAffineCover R h₃R).f i from
    awayι_coefficientMap_aux f hs (by decide) (sourceSubstitution_homogeneous R hx)
      (sourceSubstitution_homogeneous A hy)]
  rw [Category.assoc, projectiveSourceMorphism_chart]
  unfold projectiveChartMorphism
  rw [Category.assoc, awayι_coefficientMap_aux f h (by decide) hx hy]
  rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    homogeneousSubstitution_coefficientMap f h hx hy]

/-- The projective source map is a morphism over its coefficient ring. -/
@[reassoc (attr := simp)]
theorem projectiveSourceMorphism_lineToBase (h₃ : IsUnit (3 : R)) :
    projectiveSourceMorphism R h₃ ≫ lineToBase R = lineToBase R := by
  rw [lineToBase, ← Category.assoc, projectiveSourceMorphism_toSpecZero]

/-- The scheme fibre of the projective source over the closed point of `Spec ℤ_(2)`. -/
def twoLocalClosedFibreIso :
    Line (ZMod 2) ≅
      pullback (lineToBase LevelThreeAffine.TwoLocal)
        (Spec.map (CommRingCat.ofHom LevelThreeAffine.twoLocalReduction)) :=
  (isPullback_lineCoefficientMap LevelThreeAffine.twoLocalReduction).isoPullback

@[reassoc (attr := simp)]
theorem twoLocalClosedFibreIso_hom_fst :
    twoLocalClosedFibreIso.hom ≫ pullback.fst _ _ =
      lineCoefficientMap LevelThreeAffine.twoLocalReduction :=
  IsPullback.isoPullback_hom_fst _

@[reassoc (attr := simp)]
theorem twoLocalClosedFibreIso_hom_snd :
    twoLocalClosedFibreIso.hom ≫ pullback.snd _ _ = lineToBase (ZMod 2) :=
  IsPullback.isoPullback_hom_snd _

/-- Base change of the integral level-three map to the closed point. -/
def twoLocalClosedFibreMap :
    pullback (lineToBase LevelThreeAffine.TwoLocal)
        (Spec.map (CommRingCat.ofHom LevelThreeAffine.twoLocalReduction)) ⟶
      pullback (lineToBase LevelThreeAffine.TwoLocal)
        (Spec.map (CommRingCat.ofHom LevelThreeAffine.twoLocalReduction)) :=
  pullback.lift (pullback.fst _ _ ≫ twoLocal_projectiveSourceMorphism) (pullback.snd _ _) (by
    rw [Category.assoc, twoLocal_projectiveSourceMorphism, projectiveSourceMorphism_lineToBase]
    exact pullback.condition)

@[reassoc (attr := simp)]
theorem twoLocalClosedFibreMap_fst :
    twoLocalClosedFibreMap ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ twoLocal_projectiveSourceMorphism :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem twoLocalClosedFibreMap_snd :
    twoLocalClosedFibreMap ≫ pullback.snd _ _ = pullback.snd _ _ :=
  pullback.lift_snd _ _ _

/-- The quartic projective map over `𝔽₂`. -/
def modTwoProjectiveSourceMorphism : Line (ZMod 2) ⟶ Line (ZMod 2) :=
  projectiveSourceMorphism _ (by simpa only [show (3 : ZMod 2) = 1 by decide] using isUnit_one)

/-- In the closed-fibre isomorphism, specialization of the integral map is
the projective map obtained by substituting the reduced homogeneous quartics. -/
theorem twoLocalClosedFibreIso_comp_map :
    twoLocalClosedFibreIso.hom ≫ twoLocalClosedFibreMap =
      modTwoProjectiveSourceMorphism ≫ twoLocalClosedFibreIso.hom := by
  apply pullback.hom_ext
  · simp only [Category.assoc, twoLocalClosedFibreMap_fst,
      twoLocalClosedFibreIso_hom_fst_assoc, twoLocalClosedFibreIso_hom_fst]
    exact (projectiveSourceMorphism_coefficientMap LevelThreeAffine.twoLocalReduction
      twoLocal_three_isUnit _).symm
  · simp only [Category.assoc, twoLocalClosedFibreMap_snd, twoLocalClosedFibreIso_hom_snd,
      modTwoProjectiveSourceMorphism, projectiveSourceMorphism_lineToBase]

/-- On both affine charts of the closed fibre the substitution underlying the
glued map is exactly the homogeneous substitution `S ↦ (S+Z)^4, Z ↦ S³Z`. -/
theorem modTwo_sourceSubstitution :
    sourceSubstitution (ZMod 2) = MvPolynomial.eval₂Hom C
      (fun i ↦ if i = 0 then (S (ZMod 2) + Z (ZMod 2)) ^ 4
        else S (ZMod 2) ^ 3 * Z (ZMod 2)) := by
  have h (i : Fin 2) :
      MvPolynomial.map LevelThreeAffine.twoLocalReduction
        (sourceSubstitution LevelThreeAffine.TwoLocal (X i)) =
      sourceSubstitution (ZMod 2) (X i) := by
    rw [sourceSubstitution_map, MvPolynomial.map_X]
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [sourceSubstitution]
  · intro i
    fin_cases i
    · change sourceSubstitution (ZMod 2) (S (ZMod 2)) = _
      rw [MvPolynomial.eval₂Hom_X']
      change sourceSubstitution (ZMod 2) (S (ZMod 2)) = (S (ZMod 2) + Z (ZMod 2)) ^ 4
      simpa only [sourceSubstitution_S, modTwo_sourceCoordinates.1] using (h 0).symm
    · change sourceSubstitution (ZMod 2) (Z (ZMod 2)) = _
      rw [MvPolynomial.eval₂Hom_X']
      change sourceSubstitution (ZMod 2) (Z (ZMod 2)) = S (ZMod 2) ^ 3 * Z (ZMod 2)
      simpa only [sourceSubstitution_Z, modTwo_sourceCoordinates.2] using (h 1).symm

/-- The graded coordinate swap, inducing `[S:Z] ↦ [Z:S]` on `Proj`. -/
def coordinateSwapHom (R : Type) [CommRing R] : grading R →+*ᵍ grading R where
  __ := (MvPolynomial.rename (fun i : Fin 2 ↦ 1 - i)).toRingHom
  map_mem := fun h ↦ IsHomogeneous.rename_isHomogeneous h

@[simp] theorem coordinateSwapHom_X (R : Type) [CommRing R] (i : Fin 2) :
    coordinateSwapHom R (X i) = X (1 - i) :=
  MvPolynomial.rename_X _ _

private theorem coordinateSwapHom_irrelevant (R : Type) [CommRing R] :
    HomogeneousIdeal.irrelevant (grading R) ≤
      (HomogeneousIdeal.irrelevant (grading R)).map (coordinateSwapHom R) := by
  apply irrelevant_le_of_coordinates
  intro i
  have h : 1 - (1 - i) = i := by fin_cases i <;> decide
  rw [← h, ← coordinateSwapHom_X]
  exact Ideal.mem_map_of_mem (coordinateSwapHom R).toRingHom
    (HomogeneousIdeal.mem_irrelevant_of_mem (grading R) (by decide : 0 < (1 : ℕ))
      (coordinate_homogeneous R _))

/-- The projective coordinate swap, which is the Fricke map after reduction at two. -/
def coordinateSwap (R : Type) [CommRing R] : Line R ⟶ Line R :=
  Proj.map (coordinateSwapHom R) (coordinateSwapHom_irrelevant R)

theorem coordinateSwap_comp_self (R : Type) [CommRing R] :
    coordinateSwap R ≫ coordinateSwap R = 𝟙 (Line R) := by
  have h : (coordinateSwapHom R).comp (coordinateSwapHom R) = .id (grading R) := by
    apply GradedRingHom.ext
    intro x
    have ht : ((coordinateSwapHom R).toRingHom).comp (coordinateSwapHom R).toRingHom =
        RingHom.id (Coordinates R) := by
      apply MvPolynomial.ringHom_ext
      · simp [coordinateSwapHom]
      · intro i
        change coordinateSwapHom R (coordinateSwapHom R (X i)) = X i
        simp only [coordinateSwapHom_X]
        have hi : 1 - (1 - i) = i := by fin_cases i <;> decide
        rw [hi]
    exact DFunLike.congr_fun ht x
  unfold coordinateSwap
  rw [← Proj.map_comp]
  suffices ∀ g : grading R →+*ᵍ grading R,
      g = .id (grading R) → ∀ hI, Proj.map g hI = 𝟙 (Line R) by exact this _ h _
  intro g hg hI
  subst g
  exact Proj.map_id

/-- The closed-fibre target map: the source map after the characteristic-two Fricke swap. -/
def modTwoProjectiveTargetMorphism : Line (ZMod 2) ⟶ Line (ZMod 2) :=
  coordinateSwap (ZMod 2) ≫ modTwoProjectiveSourceMorphism

/-- Swapping the coordinates exchanges the closed-fibre endpoint maps. -/
theorem coordinateSwap_comp_modTwoProjectiveTargetMorphism :
    coordinateSwap (ZMod 2) ≫ modTwoProjectiveTargetMorphism = modTwoProjectiveSourceMorphism := by
  rw [modTwoProjectiveTargetMorphism, ← Category.assoc, coordinateSwap_comp_self, Category.id_comp]

/-- The polynomial substitution underlying the closed-fibre target map. -/
def modTwoTargetSubstitution : Coordinates (ZMod 2) →+* Coordinates (ZMod 2) :=
  (coordinateSwapHom (ZMod 2)).toRingHom.comp (sourceSubstitution (ZMod 2))

/-- The actual target substitution is `[(S+Z)^4 : SZ³]`. -/
theorem modTwo_targetSubstitution :
    modTwoTargetSubstitution = MvPolynomial.eval₂Hom C
      (fun i ↦ if i = 0 then (S (ZMod 2) + Z (ZMod 2)) ^ 4
        else S (ZMod 2) * Z (ZMod 2) ^ 3) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [modTwoTargetSubstitution, coordinateSwapHom, sourceSubstitution]
  · intro i
    rw [MvPolynomial.eval₂Hom_X']
    change coordinateSwapHom (ZMod 2) (sourceSubstitution (ZMod 2) (X i)) = _
    rw [modTwo_sourceSubstitution, MvPolynomial.eval₂Hom_X']
    fin_cases i
    · change coordinateSwapHom (ZMod 2) ((S (ZMod 2) + Z (ZMod 2)) ^ 4) = _
      change _ = (S (ZMod 2) + Z (ZMod 2)) ^ 4
      rw [map_pow, map_add, coordinateSwapHom_X, coordinateSwapHom_X]
      change (Z (ZMod 2) + S (ZMod 2)) ^ 4 = _
      rw [add_comm]
    · change coordinateSwapHom (ZMod 2) (S (ZMod 2) ^ 3 * Z (ZMod 2)) = _
      change _ = S (ZMod 2) * Z (ZMod 2) ^ 3
      rw [map_mul, map_pow, coordinateSwapHom_X, coordinateSwapHom_X]
      change Z (ZMod 2) ^ 3 * S (ZMod 2) = _
      rw [mul_comm]

set_option backward.isDefEq.respectTransparency false in
/-- On each genuine affine chart the target map pulls back via the homogeneous
quartic substitution after swapping the variables. -/
theorem modTwoProjectiveTargetMorphism_chart (i : Fin 2) :
    Proj.awayι (grading (ZMod 2)) (modTwoTargetSubstitution (X i))
        ((coordinateSwapHom (ZMod 2)).map_mem
          (sourceSubstitution_homogeneous _ (coordinate_homogeneous _ i))) (by decide) ≫
      modTwoProjectiveTargetMorphism =
    Spec.map (CommRingCat.ofHom
      ((Away.map (coordinateSwapHom (ZMod 2)) (sourceSubstitution (ZMod 2) (X i))).comp
        (homogeneousSubstitution (ZMod 2) (coordinate_homogeneous _ i)))) ≫
      Proj.awayι (grading (ZMod 2)) (X i) (coordinate_homogeneous _ i) (by decide) := by
  unfold modTwoProjectiveTargetMorphism modTwoProjectiveSourceMorphism coordinateSwap
  change Proj.awayι _ ((coordinateSwapHom (ZMod 2)) (sourceSubstitution (ZMod 2) (X i)))
      _ (by decide : 0 < 4) ≫ _ = _
  rw [Proj.awayι_comp_map_assoc (coordinateSwapHom _) (coordinateSwapHom_irrelevant _) (by decide)
    _ (sourceSubstitution_homogeneous _ (coordinate_homogeneous _ i))]
  rw [show Proj.awayι (grading (ZMod 2)) (sourceSubstitution (ZMod 2) (X i))
      (sourceSubstitution_homogeneous _ (coordinate_homogeneous _ i)) (by decide) ≫
        projectiveSourceMorphism (ZMod 2) _ =
      projectiveChartMorphism (ZMod 2) (coordinate_homogeneous _ i) (by decide) from
    projectiveSourceMorphism_chart _ _ i]
  unfold projectiveChartMorphism
  rw [← Category.assoc, ← Spec.map_comp]
  rfl

end

end NewmanParity.LevelThreeProjective
