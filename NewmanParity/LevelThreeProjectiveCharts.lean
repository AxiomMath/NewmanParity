import NewmanParity.LevelThreeProjectiveSource

/-!
# Polynomial coordinates on the projective charts

The homogeneous degree-zero localization at a standard coordinate of the
projective line is a polynomial ring, with variable the other coordinate
normalized by the inverted coordinate.
-/

open AlgebraicGeometry MvPolynomial HomogeneousLocalization CategoryTheory

namespace NewmanParity.LevelThreeProjective

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

variable (R : Type*) [CommRing R]

/-- Each standard coordinate is a homogeneous polynomial of degree one. -/
theorem coordinate_homogeneous (i : Fin 2) : (X i : Coordinates R) ∈ grading R 1 :=
  isHomogeneous_X R i

/-- The homogeneous ratio `X j / X i` in the `i`-th standard chart. -/
def standardRatio (i j : Fin 2) : Away (grading R) (X i) :=
  Away.mk _ (coordinate_homogeneous R i) 1 (X j) (coordinate_homogeneous R j)

@[simp] theorem standardRatio_self (i : Fin 2) : standardRatio R i i = 1 := by
  apply val_injective
  simpa only [standardRatio, Away.val_mk, val_one, pow_one] using
    Localization.mk_self (S := Submonoid.powers (X i : Coordinates R))
      ⟨X i, Submonoid.mem_powers (X i)⟩

/-- Dehomogenize with respect to the `i`-th standard coordinate. -/
def dehomogenizeCoordinates (i : Fin 2) : Coordinates R →+* Polynomial R :=
  MvPolynomial.eval₂Hom Polynomial.C (fun j ↦ if j = i then 1 else Polynomial.X)

theorem dehomogenizeCoordinates_X (i j : Fin 2) :
    dehomogenizeCoordinates R i (X j) = if j = i then 1 else Polynomial.X := by
  simp [dehomogenizeCoordinates]

/-- Evaluate the inverted coordinate at one and the other at the polynomial variable. -/
def standardChartToPolynomial (i : Fin 2) : Away (grading R) (X i) →+* Polynomial R :=
  (Localization.awayLift (dehomogenizeCoordinates R i) (X i)
    (by rw [dehomogenizeCoordinates_X, ite_eq_left rfl]; exact isUnit_one)).comp
    (algebraMap _ (Localization.Away (X i)))

/-- Evaluation of a degree-zero fraction is dehomogenization of its numerator. -/
theorem standardChartToPolynomial_mk (i : Fin 2) (n : ℕ) (a : Coordinates R)
    (ha : a ∈ grading R (n • 1)) :
    standardChartToPolynomial R i (Away.mk _ (coordinate_homogeneous R i) n a ha) =
      dehomogenizeCoordinates R i a := by
  simp only [standardChartToPolynomial, RingHom.comp_apply,
    HomogeneousLocalization.algebraMap_apply, Away.val_mk]
  rw [Localization.awayLift_mk _ _ _ 1 (by simp [dehomogenizeCoordinates_X]), one_pow, mul_one]

/-- Evaluate polynomials at the ratio of the other coordinate by the inverted one. -/
def standardChartFromPolynomial (i : Fin 2) : Polynomial R →+* Away (grading R) (X i) :=
  Polynomial.eval₂RingHom ((fromZeroRingHom (grading R) _).comp (constantCoefficients R))
    (standardRatio R i (1 - i))

@[simp] theorem standardChartFromPolynomial_X (i : Fin 2) :
    standardChartFromPolynomial R i Polynomial.X = standardRatio R i (1 - i) :=
  Polynomial.eval₂_X ..

@[simp] theorem standardChartFromPolynomial_C (i : Fin 2) (x : R) :
    standardChartFromPolynomial R i (Polynomial.C x) =
      fromZeroRingHom (grading R) _ (constantCoefficients R x) :=
  Polynomial.eval₂_C ..

private theorem standardChartToPolynomial_fromPolynomial (i : Fin 2) :
    (standardChartToPolynomial R i).comp (standardChartFromPolynomial R i) = RingHom.id _ := by
  apply Polynomial.ringHom_ext
  · intro x
    rw [RingHom.comp_apply, standardChartFromPolynomial_C]
    have hC : (C x : Coordinates R) ∈ grading R (0 • 1) := isHomogeneous_C _ _
    change standardChartToPolynomial R i
      (Away.mk _ (coordinate_homogeneous R i) 0 (C x) hC) = Polynomial.C x
    rw [standardChartToPolynomial_mk]
    simp [dehomogenizeCoordinates]
  · have hi : 1 - i ≠ i := by fin_cases i <;> decide
    rw [RingHom.comp_apply, standardChartFromPolynomial_X, standardRatio,
      standardChartToPolynomial_mk, dehomogenizeCoordinates_X, ite_eq_right hi,
      RingHom.id_apply]

private theorem standardRatio_prod_pow (i : Fin 2) (a : Fin 2 → ℕ) (n : ℕ)
    (h : ∑ j, a j = n) (ha : (∏ j, X j ^ a j : Coordinates R) ∈ grading R (n • 1)) :
    ∏ j, standardRatio R i j ^ a j =
      Away.mk (grading R) (coordinate_homogeneous R i) n (∏ j, X j ^ a j) ha := by
  apply val_injective
  change algebraMap (Away (grading R) (X i)) (Localization.Away (X i : Coordinates R))
    (∏ j, standardRatio R i j ^ a j) = _
  rw [map_prod]
  simp only [HomogeneousLocalization.algebraMap_apply, val_pow, standardRatio, Away.val_mk,
    Localization.mk_pow, pow_one, Localization.mk_prod]
  congr 1
  apply Subtype.ext
  rw [SubmonoidClass.coe_finsetProd]
  simp only [SubmonoidClass.coe_pow, Finset.prod_pow_eq_pow_sum, h]

private theorem standardChartFromPolynomial_surjective (i : Fin 2) :
    Function.Surjective (standardChartFromPolynomial R i) := by
  let f := standardChartFromPolynomial R i
  let A : Subalgebra (grading R 0) (Away (grading R) (X i)) :=
    { f.range with
      algebraMap_mem' p := by
        have hp : (p : Coordinates R).totalDegree = 0 := by
          rw [MvPolynomial.totalDegree_zero_iff_isHomogeneous]
          exact p.property
        refine ⟨Polynomial.C ((p : Coordinates R).coeff 0), ?_⟩
        rw [standardChartFromPolynomial_C]
        exact congrArg (fromZeroRingHom (grading R) _) (Subtype.ext
          ((MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hp).symm)) }
  have hA : A = ⊤ := by
    rw [← top_le_iff, ← Away.adjoin_mk_prod_pow_eq_top (coordinate_homogeneous R i) (Fin 2) X
      (adjoin_standardCoordinates R) (fun _ ↦ 1) (coordinate_homogeneous R), Algebra.adjoin_le_iff]
    intro y hy
    rcases hy with ⟨n, a, h, _, rfl⟩
    have hh : ∑ j, a j = n := by simpa using h
    rw [← standardRatio_prod_pow R i a n hh]
    apply A.prod_mem
    intro j _
    apply A.pow_mem
    by_cases hji : j = i
    · simp [hji]
    · have hji' : j = 1 - i := by
        fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim (hji rfl)
      exact ⟨Polynomial.X, by rw [hji']; exact standardChartFromPolynomial_X R i⟩
  intro x
  have hx : x ∈ A := by rw [hA]; trivial
  exact hx

/-- The standard homogeneous projective chart, with affine variable `X (1-i) / X i`. -/
def standardChartEquiv (i : Fin 2) : Polynomial R ≃+* Away (grading R) (X i) :=
  RingEquiv.ofBijective (standardChartFromPolynomial R i)
    ⟨(fun x y h ↦ by
        have hx (p : Polynomial R) :
            standardChartToPolynomial R i (standardChartFromPolynomial R i p) = p :=
          DFunLike.congr_fun (standardChartToPolynomial_fromPolynomial R i) p
        rw [← hx x, ← hx y, h]),
      standardChartFromPolynomial_surjective R i⟩

@[simp] theorem standardChartEquiv_apply (i : Fin 2) (p : Polynomial R) :
    standardChartEquiv R i p = standardChartFromPolynomial R i p := rfl

@[simp] theorem standardChartToPolynomial_standardChartEquiv (i : Fin 2) (p : Polynomial R) :
    standardChartToPolynomial R i (standardChartEquiv R i p) = p :=
  DFunLike.congr_fun (standardChartToPolynomial_fromPolynomial R i) p

theorem standardChartToPolynomial_injective (i : Fin 2) :
    Function.Injective (standardChartToPolynomial R i) := by
  intro x y h
  obtain ⟨p, rfl⟩ := (standardChartEquiv R i).surjective x
  obtain ⟨q, rfl⟩ := (standardChartEquiv R i).surjective y
  rw [standardChartToPolynomial_standardChartEquiv,
    standardChartToPolynomial_standardChartEquiv] at h
  rw [h]

/-- The standard projective chart is isomorphic to the spectrum of its polynomial coordinates. -/
def standardChartIsoSpec (i : Fin 2) :
    (Proj.basicOpen (grading R) (X i)).toScheme ≅ Spec (CommRingCat.of (Polynomial R)) :=
  Proj.basicOpenIsoSpec _ _ (coordinate_homogeneous R i) (by decide) ≪≫
    Scheme.Spec.mapIso (standardChartEquiv R i).toCommRingCatIso.op

/-- Each coordinate chart of the projective line over a normal domain is integrally closed. -/
theorem isIntegrallyClosed_standardChart [IsDomain R] [IsIntegrallyClosed R] (i : Fin 2) :
    IsIntegrallyClosed (Away (grading R) (X i)) :=
  IsIntegrallyClosed.of_equiv (standardChartEquiv R i)

end

end NewmanParity.LevelThreeProjective
