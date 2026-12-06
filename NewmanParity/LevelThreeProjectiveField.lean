import NewmanParity.LevelThreeProjectiveNormalization

/-!
# The projective source function field as rational functions

The chosen variable is the function `S/Z` on the second standard chart.
-/

open AlgebraicGeometry MvPolynomial HomogeneousLocalization CategoryTheory
open scoped LaurentPolynomial nonZeroDivisors

namespace NewmanParity.LevelThreeProjective

open LevelThreeAffine

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The polynomials in the source variable embed into its rational function field. -/
def polynomialToRatFunc : Polynomial TwoLocal →+* RatFunc ℚ :=
  chartToRatFunc.comp Polynomial.toLaurent

@[simp] theorem polynomialToRatFunc_X : polynomialToRatFunc Polynomial.X = RatFunc.X := by
  change chartToRatFunc (Polynomial.toLaurent Polynomial.X) = _
  simp [chartToRatFunc]
  rfl

@[simp] theorem polynomialToRatFunc_C (a : TwoLocal) :
    polynomialToRatFunc (Polynomial.C a) = RatFunc.C (twoLocalToRat a) := by
  change chartToRatFunc (Polynomial.toLaurent (Polynomial.C a)) = _
  simp [chartToRatFunc]

private theorem polynomialToRatFunc_injective : Function.Injective polynomialToRatFunc :=
  chartToRatFunc_injective.comp Polynomial.toLaurent_injective

private theorem isFractionRing_polynomialToRatFunc :
    letI := polynomialToRatFunc.toAlgebra
    IsFractionRing (Polynomial TwoLocal) (RatFunc ℚ) := by
  let : Algebra (Polynomial TwoLocal) (RatFunc ℚ) := polynomialToRatFunc.toAlgebra
  let : FaithfulSMul (Polynomial TwoLocal) (RatFunc ℚ) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr polynomialToRatFunc_injective
  let : Algebra TwoLocal[T;T⁻¹] (RatFunc ℚ) := chartToRatFunc.toAlgebra
  let := isFractionRing_twoLocalChart_ratFunc
  apply IsFractionRing.of_field
  intro z
  obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective TwoLocal[T;T⁻¹] z
  obtain ⟨n, p, hp⟩ := LaurentPolynomial.exists_T_pow x
  obtain ⟨m, q, hq⟩ := LaurentPolynomial.exists_T_pow y
  refine ⟨p * Polynomial.X ^ m, q * Polynomial.X ^ n, ?_⟩
  change chartToRatFunc x / chartToRatFunc y = polynomialToRatFunc _ / polynomialToRatFunc _
  have hl (a : Polynomial TwoLocal) (k : ℕ) (b : TwoLocal[T;T⁻¹])
      (h : Polynomial.toLaurent a = b * LaurentPolynomial.T k) :
      polynomialToRatFunc a = chartToRatFunc b * RatFunc.X ^ k := by
    change chartToRatFunc (Polynomial.toLaurent a) = _
    rw [h, map_mul]
    have ht : LaurentPolynomial.T (k : ℤ) = (LaurentPolynomial.T 1 : TwoLocal[T;T⁻¹]) ^ k := by
      rw [← Polynomial.toLaurent_X_pow, map_pow, Polynomial.toLaurent_X]
    rw [ht, map_pow, ← polynomialToRatFunc_X]
    change _ = chartToRatFunc b * chartToRatFunc (Polynomial.toLaurent Polynomial.X) ^ k
    rw [Polynomial.toLaurent_X]
  rw [map_mul, map_mul, map_pow, map_pow, polynomialToRatFunc_X, hl p n x hp, hl q m y hq]
  have hy' : chartToRatFunc y ≠ 0 :=
    (map_ne_zero_iff _ chartToRatFunc_injective).mpr (mem_nonZeroDivisors_iff_ne_zero.mp hy)
  apply (div_eq_div_iff hy' (mul_ne_zero (mul_ne_zero hy' (pow_ne_zero _ RatFunc.X_ne_zero))
    (pow_ne_zero _ RatFunc.X_ne_zero))).mpr
  ac_rfl

/-- The coordinate ring of the `i`-th standard chart, in polynomial coordinates. -/
def standardChartSectionsEquiv (R : Type*) [CommRing R] (i : Fin 2) :
    Polynomial R ≃+* Γ(Line R, Proj.basicOpen (grading R) (X i)) :=
  (standardChartEquiv R i).trans
    (Proj.basicOpenIsoAway _ _ (coordinate_homogeneous R i) (by decide)).commRingCatIsoToRingEquiv

private abbrev sourceStandardOpen := Proj.basicOpen (grading TwoLocal) (Z TwoLocal)

private instance : Nonempty sourceStandardOpen :=
  ⟨⟨lineZeroPrime TwoLocal, (Proj.mem_basicOpen _ _ _).mpr (fun h ↦ by
    exact MvPolynomial.X_ne_zero (1 : Fin 2) (Ideal.mem_bot.mp h))⟩⟩

/-- View a polynomial in `S/Z` as a function on the projective source. -/
def sourcePolynomialToFunctionField : Polynomial TwoLocal →+* (Line TwoLocal).functionField :=
  ((Line TwoLocal).germToFunctionField sourceStandardOpen).hom.comp
    (standardChartSectionsEquiv TwoLocal 1).toRingHom

local instance : Algebra (Polynomial TwoLocal) (Line TwoLocal).functionField :=
  sourcePolynomialToFunctionField.toAlgebra

private theorem isFractionRing_sourceFunctionField :
    IsFractionRing (Polynomial TwoLocal) (Line TwoLocal).functionField := by
  let := functionField_isFractionRing_of_isAffineOpen (Line TwoLocal) sourceStandardOpen
    (Proj.isAffineOpen_basicOpen _ _ (coordinate_homogeneous TwoLocal 1) (by decide))
  exact IsFractionRing.of_ringEquiv_left (standardChartSectionsEquiv TwoLocal 1) (fun _ ↦ rfl)

/-- The actual projective source function field is `ℚ(T)`, with `T = S/Z`. -/
def projectiveFunctionFieldEquiv : (Line TwoLocal).functionField ≃+* RatFunc ℚ := by
  let : Algebra (Polynomial TwoLocal) (RatFunc ℚ) := polynomialToRatFunc.toAlgebra
  let := isFractionRing_sourceFunctionField
  let := isFractionRing_polynomialToRatFunc
  exact (IsLocalization.algEquiv ((Polynomial TwoLocal)⁰) _ _).toRingEquiv

/-- The field identification agrees with the embedding of the affine coordinate ring. -/
theorem projectiveFunctionFieldEquiv_sourcePolynomial (p : Polynomial TwoLocal) :
    projectiveFunctionFieldEquiv (sourcePolynomialToFunctionField p) = polynomialToRatFunc p := by
  let : Algebra (Polynomial TwoLocal) (RatFunc ℚ) := polynomialToRatFunc.toAlgebra
  let := isFractionRing_sourceFunctionField
  let := isFractionRing_polynomialToRatFunc
  exact (IsLocalization.algEquiv ((Polynomial TwoLocal)⁰) (Line TwoLocal).functionField
    (RatFunc ℚ)).commutes p

/-- In particular the actual standard coordinate on the function field maps to `T`. -/
theorem projectiveFunctionFieldEquiv_sourceCoordinate :
    projectiveFunctionFieldEquiv (sourcePolynomialToFunctionField Polynomial.X) = RatFunc.X :=
  (projectiveFunctionFieldEquiv_sourcePolynomial _).trans polynomialToRatFunc_X

end

end NewmanParity.LevelThreeProjective
