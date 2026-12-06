import NewmanParity.LevelThreeAffineNormalization
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# The projective level-three source map

The source formula is expressed by two homogeneous quartics without a common
base point over the integers localized at two. Homogeneous substitution
induces the affine chart maps and commutes with restriction to their overlap.
-/

open AlgebraicGeometry MvPolynomial

namespace NewmanParity.LevelThreeProjective

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

variable (R : Type*) [CommRing R]

/-- The coordinate ring with the two homogeneous variables of a projective line. -/
abbrev Coordinates := MvPolynomial (Fin 2) R

/-- The total-degree grading on the homogeneous coordinate ring. -/
abbrev grading := MvPolynomial.homogeneousSubmodule (Fin 2) R

/-- The projective line in its total-degree presentation. -/
abbrev Line := Proj (grading R)

/-- Its first homogeneous coordinate. -/
abbrev S : Coordinates R := X 0

/-- Its second homogeneous coordinate. -/
abbrev Z : Coordinates R := X 1

/-- Homogenized numerator of the source invariant. -/
def numerator : Coordinates R := (S R + C 27 * Z R) * (S R + C 243 * Z R) ^ 3

/-- Homogenized denominator of the source invariant. -/
def denominator : Coordinates R := S R ^ 3 * Z R

/-- The homogenized numerator is of degree four. -/
theorem numerator_homogeneous : numerator R ∈ grading R 4 := by
  have h (c : R) : (S R + C c * Z R).IsHomogeneous 1 :=
    (isHomogeneous_X R (0 : Fin 2)).add ((isHomogeneous_X R (1 : Fin 2)).C_mul c)
  exact (h 27).mul ((h 243).pow 3)

/-- The homogenized denominator is of degree four. -/
theorem denominator_homogeneous : denominator R ∈ grading R 4 :=
  IsHomogeneous.mul ((isHomogeneous_X R (0 : Fin 2)).pow 3) (isHomogeneous_X R 1)

/-- The two standard coordinates generate the homogeneous coordinate algebra. -/
theorem adjoin_standardCoordinates :
    Algebra.adjoin (grading R 0) (Set.range (X : Fin 2 → Coordinates R)) = ⊤ := by
  let A := Algebra.adjoin (grading R 0) (Set.range (X : Fin 2 → Coordinates R))
  change A = ⊤
  apply top_unique
  intro p hp
  clear hp
  induction p using MvPolynomial.induction_on with
  | C a => exact A.algebraMap_mem ⟨C a, isHomogeneous_C _ _⟩
  | add p q hp hq => exact A.add_mem hp hq
  | mul_X p i hp => exact A.mul_mem hp (Algebra.subset_adjoin (Set.mem_range_self i))

/-- The two standard homogeneous charts cover the projective line. -/
theorem standardCharts_cover :
    (⨆ i : Fin 2, Proj.basicOpen (grading R) (X i)) = ⊤ :=
  Proj.iSup_basicOpen_eq_top' _ _ (fun i ↦ ⟨1, isHomogeneous_X _ i⟩)
    (adjoin_standardCoordinates R)

/-- As long as `3` is invertible, the standard homogeneous source pair has no
common base point on the projective line, including on its characteristic-two fibre. -/
theorem sourceCharts_cover (h3 : IsUnit (3 : R)) :
    Proj.basicOpen (grading R) (numerator R) ⊔ Proj.basicOpen (grading R) (denominator R) = ⊤ := by
  classical
  apply top_unique
  intro x hx
  by_contra hn
  rw [TopologicalSpace.Opens.mem_sup, Proj.mem_basicOpen, Proj.mem_basicOpen, not_or,
    not_not, not_not] at hn
  let I := x.asHomogeneousIdeal.toIdeal
  have hI : I.IsPrime := x.isPrime
  obtain ⟨hf, hg⟩ : numerator R ∈ I ∧ denominator R ∈ I := hn
  have hg' : S R ∈ I ∨ Z R ∈ I := by
    rcases hI.mem_or_mem (show S R ^ 3 * Z R ∈ I from hg) with hS | hZ
    · exact Or.inl (hI.mem_of_pow_mem _ hS)
    · exact Or.inr hZ
  have hf' : S R + C 27 * Z R ∈ I ∨ S R + C 243 * Z R ∈ I := by
    rcases hI.mem_or_mem (show (S R + C 27 * Z R) * (S R + C 243 * Z R) ^ 3 ∈ I from hf)
      with h | h
    · exact Or.inl h
    · exact Or.inr (hI.mem_of_pow_mem _ h)
  have h27 : IsUnit (C (27 : R) : Coordinates R) := by
    apply IsUnit.map C
    convert h3.pow 3 using 1
    norm_num
  have h243 : IsUnit (C (243 : R) : Coordinates R) := by
    apply IsUnit.map C
    convert h3.pow 5 using 1
    norm_num
  have unmul {c y : Coordinates R} (hc : IsUnit c) (hcy : c * y ∈ I) : y ∈ I := by
    obtain ⟨u, hu⟩ := hc
    have hh := I.mul_mem_left (↑u⁻¹ : Coordinates R) hcy
    rw [← mul_assoc, ← hu, Units.inv_mul, one_mul] at hh
    exact hh
  have hBoth : S R ∈ I ∧ Z R ∈ I := by
    rcases hg' with hS | hZ
    · refine ⟨hS, ?_⟩
      rcases hf' with hf27 | hf243
      · exact unmul h27 (by simpa using I.sub_mem hf27 hS)
      · exact unmul h243 (by simpa using I.sub_mem hf243 hS)
    · refine ⟨?_, hZ⟩
      rcases hf' with hf27 | hf243
      · simpa using I.sub_mem hf27 (I.mul_mem_left (C 27) hZ)
      · simpa using I.sub_mem hf243 (I.mul_mem_left (C 243) hZ)
  have hx' : x ∈ ⨆ i : Fin 2, Proj.basicOpen (grading R) (X i) := by rwa [standardCharts_cover]
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx'
  fin_cases i
  · exact (Proj.mem_basicOpen _ _ _).mp hi hBoth.1
  · exact (Proj.mem_basicOpen _ _ _).mp hi hBoth.2

/-- The overlap is the chart at the product of the two homogeneous quartics. -/
theorem sourceCharts_overlap :
    Proj.basicOpen (grading R) (numerator R) ⊓ Proj.basicOpen (grading R) (denominator R) =
      Proj.basicOpen (grading R) (numerator R * denominator R) :=
  (Proj.basicOpen_mul _ _ _).symm

open LevelThreeAffine in
/-- Three is a unit in the coefficient ring localized at two. -/
theorem twoLocal_three_isUnit : IsUnit (3 : TwoLocal) := by
  rw [← show algebraMap ℤ TwoLocal (3 : ℤ) = 3 by norm_num,
    IsLocalization.AtPrime.isUnit_to_map_iff TwoLocal twoPrime]
  change (3 : ℤ) ∉ twoPrime
  simpa only [twoPrime, Ideal.mem_span_singleton] using (by decide : ¬ (2 : ℤ) ∣ 3)

open LevelThreeAffine in
/-- The two source charts cover the integral projective line over `ℤ_(2)`. -/
theorem twoLocal_sourceCharts_cover :
    Proj.basicOpen (grading TwoLocal) (numerator TwoLocal) ⊔
      Proj.basicOpen (grading TwoLocal) (denominator TwoLocal) = ⊤ :=
  sourceCharts_cover _ twoLocal_three_isUnit

/-- In characteristic two the source pair is `[(S+Z)^4 : S³Z]`. -/
theorem modTwo_sourceCoordinates :
    MvPolynomial.map LevelThreeAffine.twoLocalReduction (numerator LevelThreeAffine.TwoLocal) =
        (S (ZMod 2) + Z (ZMod 2)) ^ 4 ∧
      MvPolynomial.map LevelThreeAffine.twoLocalReduction (denominator LevelThreeAffine.TwoLocal) =
        S (ZMod 2) ^ 3 * Z (ZMod 2) := by
  have h27 : (27 : Coordinates (ZMod 2)) = 1 := by
    simpa only [map_ofNat, map_one] using
      congrArg (C : ZMod 2 →+* Coordinates (ZMod 2)) (show (27 : ZMod 2) = 1 by decide +kernel)
  have h243 : (243 : Coordinates (ZMod 2)) = 1 := by
    simpa only [map_ofNat, map_one] using
      congrArg (C : ZMod 2 →+* Coordinates (ZMod 2)) (show (243 : ZMod 2) = 1 by decide +kernel)
  simp only [numerator, denominator, map_mul, map_add, map_pow, MvPolynomial.map_X,
    map_ofNat, h27, h243, one_mul, and_true]
  ring

section ChartMaps

open CategoryTheory HomogeneousLocalization

/-- The coefficient map into the degree-zero part of the homogeneous coordinate ring. -/
def constantCoefficients : R →+* grading R 0 where
  toFun a := ⟨C a, isHomogeneous_C _ _⟩
  map_one' := Subtype.ext (map_one C)
  map_mul' a b := Subtype.ext (map_mul C a b)
  map_zero' := Subtype.ext (map_zero C)
  map_add' a b := Subtype.ext (map_add C a b)

/-- The expression `F/G` on the homogeneous source chart `D₊(G)`. -/
def affineSourceCoordinate : Away (grading R) (denominator R) :=
  Away.mk (grading R) (denominator_homogeneous R) 1 (numerator R)
    (numerator_homogeneous R)

/-- The expression `G/F` on the homogeneous source chart `D₊(F)`. -/
def inverseSourceCoordinate : Away (grading R) (numerator R) :=
  Away.mk (grading R) (numerator_homogeneous R) 1 (denominator R)
    (denominator_homogeneous R)

/-- Pullback from the affine `j` chart of the target. -/
def affineLineRingMap :
    Polynomial R →+* Away (grading R) (denominator R) :=
  Polynomial.eval₂RingHom
    ((fromZeroRingHom (grading R) _).comp (constantCoefficients R)) (affineSourceCoordinate R)

/-- Pullback from the inverse-`j` chart of the target. -/
def inverseLineRingMap :
    Polynomial R →+* Away (grading R) (numerator R) :=
  Polynomial.eval₂RingHom
    ((fromZeroRingHom (grading R) _).comp (constantCoefficients R)) (inverseSourceCoordinate R)

theorem affineLineRingMap_X : affineLineRingMap R Polynomial.X = affineSourceCoordinate R :=
  Polynomial.eval₂_X ..

theorem inverseLineRingMap_X : inverseLineRingMap R Polynomial.X = inverseSourceCoordinate R :=
  Polynomial.eval₂_X ..

/-- The map from `D₊(G)` into the affine target `j`-line. -/
def affineLineMorphism :
    (Proj.basicOpen (grading R) (denominator R)).toScheme ⟶
      Spec (CommRingCat.of (Polynomial R)) :=
  (Proj.basicOpenIsoSpec _ _ (denominator_homogeneous R) (by decide)).hom ≫
    Spec.map (CommRingCat.ofHom (affineLineRingMap R))

/-- The map from `D₊(F)` into the affine target inverse-`j` line. -/
def inverseLineMorphism :
    (Proj.basicOpen (grading R) (numerator R)).toScheme ⟶
      Spec (CommRingCat.of (Polynomial R)) :=
  (Proj.basicOpenIsoSpec _ _ (numerator_homogeneous R) (by decide)).hom ≫
    Spec.map (CommRingCat.ofHom (inverseLineRingMap R))

/-- Restriction from `D₊(G)` to the intersection `D₊(FG)`. -/
def affineLineRestriction : Away (grading R) (denominator R) →+*
    Away (grading R) (numerator R * denominator R) :=
  awayMap _ (numerator_homogeneous R) (mul_comm _ _)

/-- Restriction from `D₊(F)` to the intersection `D₊(FG)`. -/
def inverseLineRestriction : Away (grading R) (numerator R) →+*
    Away (grading R) (numerator R * denominator R) :=
  awayMap _ (denominator_homogeneous R) rfl

/-- The two pulled-back coordinates are inverse on the actual homogeneous overlap. -/
theorem restricted_coordinates_mul :
    affineLineRestriction R (affineLineRingMap R Polynomial.X) *
      inverseLineRestriction R (inverseLineRingMap R Polynomial.X) = 1 := by
  rw [affineLineRingMap_X, inverseLineRingMap_X]
  apply HomogeneousLocalization.val_injective
  simp only [affineLineRestriction, inverseLineRestriction, affineSourceCoordinate,
    inverseSourceCoordinate, awayMap_mk, pow_one, Away.val_mk, HomogeneousLocalization.val_mul,
    HomogeneousLocalization.val_one]
  rw [Localization.mk_eq_mk', ← IsLocalization.mk'_mul,
    IsLocalization.mk'_eq_iff_eq_mul, one_mul]
  exact congrArg (algebraMap (Coordinates R) (Localization.Away (numerator R * denominator R)))
    (show (numerator R * numerator R) * (denominator R * denominator R) =
      (numerator R * denominator R) * (numerator R * denominator R) by ac_rfl)

end ChartMaps

section Substitution

open HomogeneousLocalization CategoryTheory

/-- The homogeneous substitution sending the two projective target coordinates to `F` and `G`. -/
def sourceSubstitution : Coordinates R →+* Coordinates R :=
  MvPolynomial.eval₂Hom C (fun i ↦ if i = 0 then numerator R else denominator R)

@[simp] theorem sourceSubstitution_S : sourceSubstitution R (S R) = numerator R := by
  simp [sourceSubstitution]

@[simp] theorem sourceSubstitution_Z : sourceSubstitution R (Z R) = denominator R := by
  simp [sourceSubstitution]

/-- The quartic substitution multiplies the degree of a homogeneous polynomial by four. -/
theorem sourceSubstitution_homogeneous {f : Coordinates R} {n : ℕ}
    (hf : f ∈ grading R n) : sourceSubstitution R f ∈ grading R (4 * n) := by
  apply (show f.IsHomogeneous n from hf).eval₂ _ _ (isHomogeneous_C _)
  intro i
  split
  · exact numerator_homogeneous R
  · exact denominator_homogeneous R

private def localizedSubstitution (f : Coordinates R) :
    Localization.Away f →+* Localization.Away (sourceSubstitution R f) :=
  IsLocalization.map (M := Submonoid.powers f) (T := Submonoid.powers (sourceSubstitution R f))
    _ (sourceSubstitution R) (by rw [← Submonoid.map_le_iff_le_comap, Submonoid.map_powers])

private theorem localizedSubstitution_mk (f : Coordinates R) (n : ℕ) (a : Coordinates R) :
    localizedSubstitution R f (Localization.mk a ⟨f ^ n, ⟨n, rfl⟩⟩) =
      Localization.mk (sourceSubstitution R a)
        (⟨sourceSubstitution R f ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers (sourceSubstitution R f)) := by
  simp only [localizedSubstitution, Localization.mk_eq_mk', IsLocalization.map_mk']
  congr 1
  exact Subtype.ext (map_pow _ _ _)

private theorem homogeneousSubstitution_exists {f : Coordinates R} {d : ℕ}
    (hf : f ∈ grading R d) (a : Away (grading R) f) :
    ∃ b : Away (grading R) (sourceSubstitution R f),
      b.val = localizedSubstitution R f a.val := by
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective _ hf a
  refine ⟨Away.mk _ (sourceSubstitution_homogeneous R hf) n (sourceSubstitution R a) ?_, ?_⟩
  · simpa only [nsmul_eq_mul, mul_left_comm] using sourceSubstitution_homogeneous R ha
  · simp only [Away.val_mk, localizedSubstitution_mk]

/-- Pullback by `[F:G]` between actual degree-zero homogeneous localizations. -/
def homogeneousSubstitution {f : Coordinates R} {d : ℕ} (hf : f ∈ grading R d) :
    Away (grading R) f →+* Away (grading R) (sourceSubstitution R f) := by
  let g := fun a ↦ (homogeneousSubstitution_exists R hf a).choose
  have hg (a) : (g a).val = localizedSubstitution R f a.val :=
    (homogeneousSubstitution_exists R hf a).choose_spec
  exact
    { toFun := g
      map_one' := val_injective _ (by simp only [hg, val_one, map_one])
      map_mul' a b := val_injective _ (by simp only [hg, val_mul, map_mul])
      map_zero' := val_injective _ (by simp only [hg, val_zero, map_zero])
      map_add' a b := val_injective _ (by simp only [hg, val_add, map_add]) }

private theorem homogeneousSubstitution_val {f : Coordinates R} {d : ℕ}
    (hf : f ∈ grading R d) (a : Away (grading R) f) :
    (homogeneousSubstitution R hf a).val = localizedSubstitution R f a.val :=
  (homogeneousSubstitution_exists R hf a).choose_spec

/-- Pullback of a homogeneous fraction is substitution in its numerator and denominator. -/
theorem homogeneousSubstitution_mk {f : Coordinates R} {d : ℕ}
    (hf : f ∈ grading R d) (n : ℕ) (a : Coordinates R) (ha : a ∈ grading R (n • d)) :
    homogeneousSubstitution R hf (Away.mk _ hf n a ha) =
      Away.mk _ (sourceSubstitution_homogeneous R hf) n (sourceSubstitution R a)
        (by simpa only [nsmul_eq_mul, mul_left_comm] using
          sourceSubstitution_homogeneous R ha) := by
  apply val_injective
  simp only [homogeneousSubstitution_val, Away.val_mk, localizedSubstitution_mk]

/-- Degree-zero substitution commutes with restriction to the intersection of two charts. -/
theorem homogeneousSubstitution_restriction {f g : Coordinates R} {d e : ℕ}
    (hf : f ∈ grading R d) (hg : g ∈ grading R e) :
    (awayMap (grading R) (sourceSubstitution_homogeneous R hg)
      (map_mul (sourceSubstitution R) f g)).comp (homogeneousSubstitution R hf) =
      (homogeneousSubstitution R (SetLike.mul_mem_graded hf hg)).comp
        (awayMap (grading R) hg rfl) := by
  ext a
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective _ hf a
  simp only [RingHom.comp_apply, homogeneousSubstitution_mk, awayMap_mk, map_mul, map_pow,
    Away.val_mk]

/-- The chart map induced by the homogeneous quartic substitution. -/
def projectiveChartMorphism {f : Coordinates R} {d : ℕ} (hf : f ∈ grading R d) (hd : 0 < d) :
    Spec (CommRingCat.of (Away (grading R) (sourceSubstitution R f))) ⟶ Line R :=
  Spec.map (CommRingCat.ofHom (homogeneousSubstitution R hf)) ≫
    Proj.awayι _ _ hf hd

/-- Restricting a projective chart map to the product chart gives the product chart map. -/
theorem projectiveChartMorphism_restriction {f g x : Coordinates R} {d e : ℕ}
    (hf : f ∈ grading R d) (hg : g ∈ grading R e) (hd : 0 < d) (hx : x = f * g) :
    Spec.map (CommRingCat.ofHom
      (awayMap (grading R) (sourceSubstitution_homogeneous R hg)
        ((congrArg (sourceSubstitution R) hx).trans (map_mul _ _ _)))) ≫
      projectiveChartMorphism R hf hd =
      projectiveChartMorphism R (hx ▸ SetLike.mul_mem_graded hf hg)
        (hd.trans_le (Nat.le_add_right d e)) := by
  subst x
  unfold projectiveChartMorphism
  rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    homogeneousSubstitution_restriction R hf hg]
  rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, Proj.SpecMap_awayMap_awayι]

private theorem projectiveChartMorphism_congr_degree {f : Coordinates R} {d e : ℕ}
    (h : d = e) (hf : f ∈ grading R d) (hg : f ∈ grading R e) (hd : 0 < d) (he : 0 < e) :
    projectiveChartMorphism R hf hd = projectiveChartMorphism R hg he := by
  subst e
  rfl

private theorem projectiveChartMorphism_compatible {f g : Coordinates R} {d e : ℕ}
    (hf : f ∈ grading R d) (hg : g ∈ grading R e) (hd : 0 < d) (he : 0 < e) :
    let i := Proj.awayι (grading R) _ (sourceSubstitution_homogeneous R hf) (by omega)
    let j := Proj.awayι (grading R) _ (sourceSubstitution_homogeneous R hg) (by omega)
    Limits.pullback.fst i j ≫ projectiveChartMorphism R hf hd =
      Limits.pullback.snd i j ≫ projectiveChartMorphism R hg he := by
  dsimp only
  let e₀ := Proj.pullbackAwayιIso (grading R) (sourceSubstitution_homogeneous R hf)
    (show 0 < 4 * d by omega) (sourceSubstitution_homogeneous R hg)
    (show 0 < 4 * e by omega) (map_mul (sourceSubstitution R) f g)
  rw [← cancel_epi e₀.inv]
  dsimp only [e₀]
  simp only [Proj.pullbackAwayιIso_inv_fst_assoc, Proj.pullbackAwayιIso_inv_snd_assoc]
  rw [projectiveChartMorphism_restriction R hf hg hd rfl,
    projectiveChartMorphism_restriction R hg hf he (mul_comm f g)]
  exact projectiveChartMorphism_congr_degree R (Nat.add_comm d e) _ _ _ _

private theorem exists_sourceChart (h3 : IsUnit (3 : R)) (x : Line R) :
    ∃ i : Fin 2, x ∈ Proj.basicOpen (grading R) (sourceSubstitution R (X i)) := by
  have hx : x ∈ Proj.basicOpen (grading R) (numerator R) ⊔
      Proj.basicOpen (grading R) (denominator R) := by rw [sourceCharts_cover R h3]; trivial
  rcases TopologicalSpace.Opens.mem_sup.mp hx with h | h
  · exact ⟨0, by simpa only [sourceSubstitution_S] using h⟩
  · exact ⟨1, by simpa only [sourceSubstitution_Z] using h⟩

/-- The affine cover of the projective source by `D₊(F)` and `D₊(G)`. -/
def sourceAffineCover (h3 : IsUnit (3 : R)) : (Line R).AffineOpenCover where
  I₀ := Fin 2
  X i := CommRingCat.of (Away (grading R) (sourceSubstitution R (MvPolynomial.X i)))
  f i := Proj.awayι (grading R) _ (sourceSubstitution_homogeneous R (isHomogeneous_X R i))
    (by decide)
  map_prop _ := inferInstance
  idx x := (exists_sourceChart R h3 x).choose
  covers x := by
    change x ∈ (Proj.awayι (grading R) _ _ _).opensRange
    rw [Proj.opensRange_awayι]
    exact (exists_sourceChart R h3 x).choose_spec

/-- The projective source morphism `[S:Z] ↦ [F:G]` glued on the two homogeneous charts. -/
def projectiveSourceMorphism (h3 : IsUnit (3 : R)) : Line R ⟶ Line R :=
  (sourceAffineCover R h3).openCover.glueMorphisms
    (fun i ↦ projectiveChartMorphism R (isHomogeneous_X R i) (by decide))
    (fun i j ↦ projectiveChartMorphism_compatible R (isHomogeneous_X R i)
      (isHomogeneous_X R j) (by decide) (by decide))

/-- The projective source morphism restricts to the homogeneous substitution on each chart. -/
theorem projectiveSourceMorphism_chart (h3 : IsUnit (3 : R)) (i : Fin 2) :
    (sourceAffineCover R h3).f i ≫ projectiveSourceMorphism R h3 =
      projectiveChartMorphism R (isHomogeneous_X R i) (by decide) :=
  (sourceAffineCover R h3).openCover.ι_glueMorphisms _ _ i

open LevelThreeAffine in
/-- The projective source morphism over the integers localized at two. -/
def twoLocal_projectiveSourceMorphism : Line TwoLocal ⟶ Line TwoLocal :=
  projectiveSourceMorphism _ twoLocal_three_isUnit

private theorem sourceSubstitution_fixes_constants (a : grading R 0) :
    sourceSubstitution R a = a := by
  have hd : (a : Coordinates R).totalDegree = 0 := by
    rw [MvPolynomial.totalDegree_zero_iff_isHomogeneous]
    exact a.property
  change sourceSubstitution R (a : Coordinates R) = _
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hd]
  simp [sourceSubstitution]

/-- Homogeneous substitution fixes the scalars on each chart. -/
theorem homogeneousSubstitution_fromZeroRingHom {f : Coordinates R} {d : ℕ}
    (hf : f ∈ grading R d) :
    (homogeneousSubstitution R hf).comp (fromZeroRingHom _ (Submonoid.powers f)) =
      fromZeroRingHom _ (Submonoid.powers (sourceSubstitution R f)) := by
  apply RingHom.ext
  intro a
  apply val_injective
  simp only [RingHom.comp_apply, homogeneousSubstitution_val]
  change localizedSubstitution R f (Localization.mk (a : Coordinates R) 1) =
    Localization.mk (a : Coordinates R) (1 : Submonoid.powers (sourceSubstitution R f))
  simp only [localizedSubstitution, Localization.mk_eq_mk', IsLocalization.map_mk',
    sourceSubstitution_fixes_constants]
  congr 1
  exact Subtype.ext (map_one (sourceSubstitution R))

private theorem projectiveChartMorphism_toSpecZero {f : Coordinates R} {d : ℕ}
    (hf : f ∈ grading R d) (hd : 0 < d) :
    projectiveChartMorphism R hf hd ≫ Proj.toSpecZero (grading R) =
      Proj.awayι (grading R) _ (sourceSubstitution_homogeneous R hf) (by omega) ≫
        Proj.toSpecZero (grading R) := by
  unfold projectiveChartMorphism
  rw [Category.assoc, Proj.awayι_toSpecZero,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp, homogeneousSubstitution_fromZeroRingHom]
  rw [Proj.awayι_toSpecZero]

/-- The glued projective source map is a morphism over the coefficient ring. -/
theorem projectiveSourceMorphism_toSpecZero (h3 : IsUnit (3 : R)) :
    projectiveSourceMorphism R h3 ≫ Proj.toSpecZero (grading R) =
      Proj.toSpecZero (grading R) := by
  apply (sourceAffineCover R h3).openCover.hom_ext
  intro i
  change Fin 2 at i
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ Proj.toSpecZero (grading R)) (projectiveSourceMorphism_chart R h3 i)).trans
      (projectiveChartMorphism_toSpecZero R (isHomogeneous_X R i) (by decide)))

/-- The glued morphism of projective lines is proper. -/
theorem isProper_projectiveSourceMorphism (h3 : IsUnit (3 : R)) :
    IsProper (projectiveSourceMorphism R h3) := by
  classical
  let : Algebra.FiniteType (grading R 0) (Coordinates R) := ⟨⟨
    Finset.univ.image (X : Fin 2 → Coordinates R), by
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
      exact adjoin_standardCoordinates R⟩⟩
  have : IsProper (projectiveSourceMorphism R h3 ≫ Proj.toSpecZero (grading R)) := by
    rw [projectiveSourceMorphism_toSpecZero]
    infer_instance
  exact IsProper.of_comp _ (Proj.toSpecZero (grading R))

private theorem homogeneousSubstitution_localizationElem_pow {f g : Coordinates R} {d e : ℕ}
    (hf : f ∈ grading R d) (hg : g ∈ grading R e) :
    homogeneousSubstitution R hf (Away.isLocalizationElem hf hg) ^ 4 =
      Away.isLocalizationElem (sourceSubstitution_homogeneous R hf)
        (sourceSubstitution_homogeneous R hg) := by
  unfold Away.isLocalizationElem
  rw [homogeneousSubstitution_mk]
  apply val_injective
  simp only [val_pow, Away.val_mk, Localization.mk_pow, map_pow, ← pow_mul]
  congr 1
  · rw [Nat.mul_comm d 4]
  · apply Subtype.ext
    change (sourceSubstitution R f ^ e) ^ 4 = sourceSubstitution R f ^ (4 * e)
    rw [← pow_mul, Nat.mul_comm e 4]

private theorem projectiveChartMorphism_preimage_basicOpen {f g : Coordinates R} {d e : ℕ}
    (hf : f ∈ grading R d) (hg : g ∈ grading R e) (hd : 0 < d) (he : 0 < e) :
    projectiveChartMorphism R hf hd ⁻¹ᵁ Proj.basicOpen (grading R) g =
      Proj.awayι (grading R) _ (sourceSubstitution_homogeneous R hf) (by omega) ⁻¹ᵁ
        Proj.basicOpen (grading R) (sourceSubstitution R g) := by
  unfold projectiveChartMorphism
  rw [Scheme.Hom.comp_base, TopologicalSpace.Opens.map_comp_obj,
    Proj.awayι_preimage_basicOpen _ hf hd hg he, SpecMap_preimage_basicOpen,
    Proj.awayι_preimage_basicOpen _ (sourceSubstitution_homogeneous R hf) (by omega)
      (sourceSubstitution_homogeneous R hg) (by omega)]
  change PrimeSpectrum.basicOpen (homogeneousSubstitution R hf (Away.isLocalizationElem hf hg)) =
    PrimeSpectrum.basicOpen (Away.isLocalizationElem (sourceSubstitution_homogeneous R hf)
      (sourceSubstitution_homogeneous R hg))
  rw [← homogeneousSubstitution_localizationElem_pow R hf hg,
    PrimeSpectrum.basicOpen_pow _ 4 (by decide)]

/-- Pullback of a positive-degree homogeneous basic open is the basic open of its substitution. -/
theorem projectiveSourceMorphism_preimage_basicOpen (h3 : IsUnit (3 : R))
    {g : Coordinates R} {e : ℕ} (hg : g ∈ grading R e) (he : 0 < e) :
    projectiveSourceMorphism R h3 ⁻¹ᵁ Proj.basicOpen (grading R) g =
      Proj.basicOpen (grading R) (sourceSubstitution R g) := by
  ext x
  obtain ⟨i, hi⟩ := exists_sourceChart R h3 x
  let : IsOpenImmersion ((sourceAffineCover R h3).f i) :=
    (sourceAffineCover R h3).map_prop i
  have hx : x ∈ ((sourceAffineCover R h3).f i).opensRange := by
    change x ∈ (Proj.awayι (grading R) _ _ _).opensRange
    rw [Proj.opensRange_awayι]
    exact hi
  obtain ⟨y, rfl⟩ := Scheme.Hom.mem_opensRange.mp hx
  change y ∈ ((sourceAffineCover R h3).f i ≫ projectiveSourceMorphism R h3) ⁻¹ᵁ
      Proj.basicOpen (grading R) g ↔
    y ∈ (sourceAffineCover R h3).f i ⁻¹ᵁ
      Proj.basicOpen (grading R) (sourceSubstitution R g)
  rw [projectiveSourceMorphism_chart]
  exact (congrArg (fun V ↦ y ∈ V)
    (projectiveChartMorphism_preimage_basicOpen R (isHomogeneous_X R i) hg (by decide) he)).to_iff

/-- The inverse images of the standard affine opens are affine, so the source map is affine. -/
theorem isAffineHom_projectiveSourceMorphism (h3 : IsUnit (3 : R)) :
    IsAffineHom (projectiveSourceMorphism R h3) := by
  apply isAffineHom_of_forall_exists_isAffineOpen
  intro x
  have hx : x ∈ ⨆ i : Fin 2, Proj.basicOpen (grading R) (X i) := by
    rw [standardCharts_cover]
    trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  refine ⟨_, hi, Proj.isAffineOpen_basicOpen _ _ (isHomogeneous_X R i) (by decide), ?_⟩
  rw [projectiveSourceMorphism_preimage_basicOpen R h3 (isHomogeneous_X R i) (by decide)]
  exact Proj.isAffineOpen_basicOpen _ _ (sourceSubstitution_homogeneous R (isHomogeneous_X R i))
    (by decide)

/-- The projective source morphism `[F:G]` is finite. -/
theorem isFinite_projectiveSourceMorphism (h3 : IsUnit (3 : R)) :
    IsFinite (projectiveSourceMorphism R h3) :=
  IsFinite.iff_isProper_and_isAffineHom.mpr
    ⟨isProper_projectiveSourceMorphism R h3, isAffineHom_projectiveSourceMorphism R h3⟩

end Substitution

end

end NewmanParity.LevelThreeProjective
