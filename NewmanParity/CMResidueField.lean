import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.Integral

/-!
# A common place above two for the complex algebraic integers

Extend the localization above `(2)` of the actual embedded integers to a
valuation ring of `ℂ`. Its residue has characteristic two, and restriction
to the integral closure gives a single reduction map for all CM values.
-/

namespace NewmanParity

private def complexIntegers : Subring ℂ := (Int.castRingHom ℂ).range

private theorem two_nonunit_complexIntegers : ¬ IsUnit (2 : complexIntegers) := by
  intro h
  obtain ⟨a, ha⟩ := isUnit_iff_exists_inv.mp h
  obtain ⟨m, hm⟩ := a.property
  have he : (2 : ℂ) * (m : ℂ) = 1 := by
    have hh := congrArg Subtype.val ha
    change ((2 : complexIntegers) : ℂ) * (a : ℂ) = 1 at hh
    rw [show ((2 : complexIntegers) : ℂ) = 2 from map_ofNat complexIntegers.subtype 2, ← hm] at hh
    exact hh
  have hh : (2 : ℤ) * m = 1 := by exact_mod_cast he
  omega

/-- There is a valuation ring of `ℂ` in which two belongs to the maximal ideal. -/
theorem exists_complexTwoValuationSubring : ∃ A : ValuationSubring ℂ,
    A.valuation (2 : ℂ) < 1 := by
  let I : Ideal complexIntegers := Ideal.span {2}
  have hI : I ≠ ⊤ := fun h ↦ two_nonunit_complexIntegers (Ideal.span_singleton_eq_top.mp h)
  obtain ⟨A, _, hA⟩ := Ideal.image_subset_nonunits_valuationSubring I hI
  have h2 : (2 : complexIntegers) ∈ I := Ideal.subset_span (by simp)
  have hn : (2 : ℂ) ∈ A.nonunits :=
    hA ⟨(2 : complexIntegers), h2, map_ofNat complexIntegers.subtype 2⟩
  obtain ⟨ha, hm⟩ := A.mem_nonunits_iff_exists_mem_maximalIdeal.mp hn
  exact ⟨A, (A.valuation_lt_one_iff ⟨(2 : ℂ), ha⟩).mp hm⟩

/-- A common valuation ring of characteristic-zero complex numbers at two. -/
noncomputable def complexTwoValuationSubring : ValuationSubring ℂ :=
  exists_complexTwoValuationSubring.choose

/-- The chosen valuation is nontrivial on two. -/
theorem complexTwoValuation_lt_one : complexTwoValuationSubring.valuation (2 : ℂ) < 1 :=
  exists_complexTwoValuationSubring.choose_spec

/-- All algebraic integers over `ℤ` lie in every valuation ring of `ℂ`. -/
def complexIntegralToValuationSubring (A : ValuationSubring ℂ) : (integralClosure ℤ ℂ) →+* A :=
  Subring.inclusion (show (integralClosure ℤ ℂ).toSubring ≤ A.toSubring from fun z hz ↦
    (A.valuation_le_one_iff z).mp ((ValuationRing.integers A ℂ).isIntegral_iff_v_le_one.mp
      ((show IsIntegral ℤ z from hz).tower_top (A := A))))

/-- The residue field of the common place at two. -/
abbrev ComplexTwoResidue := IsLocalRing.ResidueField complexTwoValuationSubring

instance : CharP ComplexTwoResidue 2 := by
  apply (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr
  let A := complexTwoValuationSubring
  have ha : (2 : A) ∈ IsLocalRing.maximalIdeal A := by
    apply (A.valuation_lt_one_iff (2 : A)).mpr
    simpa only [show ((2 : A) : ℂ) = 2 from map_ofNat A.toSubring.subtype 2]
      using complexTwoValuation_lt_one
  have he := (IsLocalRing.residue_eq_zero_iff (2 : A)).mpr ha
  change (2 : ComplexTwoResidue) = 0
  simpa only [map_ofNat] using he

/-- Reduce all complex algebraic integers at the common place above `2`. -/
noncomputable def complexTwoResidueMap : (integralClosure ℤ ℂ) →+* ComplexTwoResidue :=
  (IsLocalRing.residue complexTwoValuationSubring).comp
    (complexIntegralToValuationSubring complexTwoValuationSubring)

/-- A complex algebraic integer has nonzero residue exactly when it is a
unit at the chosen place. -/
theorem complexTwoResidueMap_ne_zero_iff (z : integralClosure ℤ ℂ) :
    complexTwoResidueMap z ≠ 0 ↔ complexTwoValuationSubring.valuation (z : ℂ) = 1 := by
  exact (IsLocalRing.residue_ne_zero_iff_isUnit _).trans
    (complexTwoValuationSubring.valuation_eq_one_iff _)

/-- Equality of two residues is equivalent to the difference lying in the
maximal ideal of the actual common valuation ring. -/
theorem complexTwoResidueMap_eq_iff_sub_valuation_lt_one (x y : integralClosure ℤ ℂ) :
    complexTwoResidueMap x = complexTwoResidueMap y ↔
      complexTwoValuationSubring.valuation ((x : ℂ) - (y : ℂ)) < 1 := by
  rw [← sub_eq_zero, ← map_sub]
  let A := complexTwoValuationSubring
  let z := complexIntegralToValuationSubring A (x - y)
  change IsLocalRing.residue A z = 0 ↔ A.valuation (z : ℂ) < 1
  exact (IsLocalRing.residue_eq_zero_iff z).trans (A.valuation_lt_one_iff z)

/-- The same common reduction with values in an algebraically closed field. -/
noncomputable def complexTwoAlgClosedResidueMap :
    (integralClosure ℤ ℂ) →+* AlgebraicClosure ComplexTwoResidue :=
  (algebraMap ComplexTwoResidue _).comp complexTwoResidueMap

end NewmanParity
