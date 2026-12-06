import NewmanParity.LevelThreeProjectiveCharts
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.RingTheory.LocalProperties.IntegrallyClosed

/-!
# The generic point and normality of the projective line

The projective source over a normal domain has integrally closed stalks and
integrally closed coordinate rings on its nonempty affine opens.
-/

open AlgebraicGeometry MvPolynomial HomogeneousLocalization CategoryTheory TopologicalSpace

namespace NewmanParity.LevelThreeProjective

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

variable (R : Type*) [CommRing R] [IsDomain R]

/-- The homogeneous zero prime is a point of the projective line over a domain. -/
def lineZeroPrime : Line R where
  asHomogeneousIdeal := ⊥
  isPrime := show (⊥ : Ideal (Coordinates R)).IsPrime from Ideal.isPrime_bot
  not_irrelevant_le h := by
    have hx : (X (0 : Fin 2) : Coordinates R) ∈ HomogeneousIdeal.irrelevant (grading R) := by
      rw [HomogeneousIdeal.mem_irrelevant_iff]
      exact DirectSum.decompose_of_mem_ne (grading R) (isHomogeneous_X R 0) (by decide)
    exact MvPolynomial.X_ne_zero (0 : Fin 2) (Ideal.mem_bot.mp (h hx))

/-- The homogeneous zero prime is generic. -/
theorem lineZeroPrime_isGenericPoint :
    IsGenericPoint (lineZeroPrime R) (Set.univ : Set (Line R)) := by
  rw [isGenericPoint_def, Set.eq_univ_iff_forall]
  intro x
  exact (ProjectiveSpectrum.le_iff_mem_closure _ _ x).mp
    (show (⊥ : HomogeneousIdeal (grading R)) ≤ _ from bot_le)

omit [IsDomain R] in
private theorem exists_standardChart (x : Line R) :
    ∃ i : Fin 2, x ∈ Proj.basicOpen (grading R) (X i) := by
  apply Opens.mem_iSup.mp
  rw [standardCharts_cover]
  trivial

private def standardOpenCover : (Line R).AffineOpenCover where
  I₀ := Fin 2
  X i := CommRingCat.of (Away (grading R) (X i))
  f i := Proj.awayι (grading R) _ (coordinate_homogeneous R i) (by decide)
  map_prop _ := inferInstance
  idx x := (exists_standardChart R x).choose
  covers x := by
    change x ∈ (Proj.awayι (grading R) _ _ _).opensRange
    rw [Proj.opensRange_awayι]
    exact (exists_standardChart R x).choose_spec

/-- The projective line over a domain is integral. -/
instance isIntegral_line : IsIntegral (Line R) := by
  have h₁ : IrreducibleSpace (Line R) := by
    rw [irreducibleSpace_def]
    exact (lineZeroPrime_isGenericPoint R).isIrreducible
  have h₂ : IsReduced (Line R) := by
    let 𝒰 := (standardOpenCover R).openCover
    have (i : 𝒰.I₀) : IsDomain ((standardOpenCover R).X i) :=
      (standardChartEquiv R i).symm.toMulEquiv.isDomain _
    have (i : 𝒰.I₀) : IsReduced (𝒰.X i) := inferInstanceAs (IsReduced (Spec _))
    exact IsReduced.of_openCover _ 𝒰
  exact isIntegral_of_irreducibleSpace_of_isReduced _

/-- The topological generic point of the projective line is its homogeneous zero prime. -/
theorem genericPoint_line : genericPoint (Line R) = lineZeroPrime R :=
  ((lineZeroPrime_isGenericPoint R).eq (genericPoint_spec (Line R))).symm

/-- The local rings of the projective line over an integrally closed domain
are integrally closed. -/
theorem isIntegrallyClosed_line_stalk [IsIntegrallyClosed R] (x : Line R) :
    IsIntegrallyClosed ((Line R).presheaf.stalk x) := by
  obtain ⟨i, hx⟩ := exists_standardChart R x
  let U := Proj.basicOpen (grading R) (X i)
  have hU : IsAffineOpen U := Proj.isAffineOpen_basicOpen _ _ (isHomogeneous_X R i) (by decide)
  let y : U := ⟨x, hx⟩
  let : Nonempty U := ⟨y⟩
  let e := (Proj.basicOpenIsoAway (grading R) _ (isHomogeneous_X R i) (by decide))
  let : IsIntegrallyClosed (Away (grading R) (X i)) := isIntegrallyClosed_standardChart R i
  have : IsIntegrallyClosed Γ(Line R, U) := .of_equiv e.commRingCatIsoToRingEquiv
  let : Algebra Γ(Line R, U) ((Line R).presheaf.stalk x) :=
    TopCat.Presheaf.algebra_section_stalk _ y
  let := hU.isLocalization_stalk y
  exact isIntegrallyClosed_of_isLocalization _ (hU.primeIdealOf y).asIdeal.primeCompl
    (hU.primeIdealOf y).asIdeal.primeCompl_le_nonZeroDivisors

/-- Every nonempty affine open of the projective line over an integrally closed domain
has integrally closed sections. -/
theorem isIntegrallyClosed_line_affineSections [IsIntegrallyClosed R]
    (U : (Line R).Opens) (hU : IsAffineOpen U) [Nonempty U] :
    IsIntegrallyClosed Γ(Line R, U) := by
  let A := Γ(Line R, U)
  let S (P : Ideal A) [hP : P.IsMaximal] : Type _ :=
    (Line R).presheaf.stalk (hU.fromSpec ⟨P, hP.isPrime⟩)
  let alg (P : Ideal A) [P.IsMaximal] : Algebra A (S P) := TopCat.Presheaf.algebra_section_stalk _ _
  let loc (P : Ideal A) [hP : P.IsMaximal] :
      @IsLocalization.AtPrime (R := A) (S := S P) _ _ (alg P) P hP.isPrime :=
    hU.isLocalization_stalk' ⟨P, hP.isPrime⟩ (hU.isoSpec.inv _).property
  exact @IsIntegrallyClosed.of_isLocalization_maximal A _ S (fun P _ ↦ inferInstance) alg loc _
    (fun P _ ↦
    isIntegrallyClosed_line_stalk R (hU.fromSpec ⟨P, Ideal.IsMaximal.isPrime' P⟩))

end

end NewmanParity.LevelThreeProjective
