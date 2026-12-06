import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.TensorProduct.MonoidAlgebra
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The affine normalization for the level-three source map

Above the affine source-invariant line, the level-three coordinate is invertible.
The Laurent polynomial ring carries the source map given by the level-three rational formula.
-/

open Polynomial
open scoped LaurentPolynomial TensorProduct

namespace NewmanParity
namespace LevelThreeAffine

noncomputable section

variable (R : Type*) [CommRing R]

private theorem isIntegrallyClosed_laurent [IsDomain R] [IsIntegrallyClosed R] :
    IsIntegrallyClosed R[T;T⁻¹] :=
  isIntegrallyClosed_of_isLocalization _ (Submonoid.powers (X : R[X]))
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero X_ne_zero))

/-- The pullback of the classical source invariant to the Laurent chart. -/
noncomputable def sourceJ : R[T;T⁻¹] :=
  (LaurentPolynomial.T 1 + 27) * (LaurentPolynomial.T 1 + 243) ^ 3 * LaurentPolynomial.T (-3)

/-- The pullback from the affine `j`-line to the Laurent chart. -/
noncomputable def sourceMap : R[X] →ₐ[R] R[T;T⁻¹] := aeval (sourceJ R)

/-- The algebra structure over the affine `j`-line given by `sourceMap`. -/
@[instance_reducible] noncomputable def sourceAlgebra : Algebra R[X] R[T;T⁻¹] :=
  (sourceMap R).toRingHom.toAlgebra

attribute [local instance] sourceAlgebra

local instance (priority := 2000) : Module R[X] R[T;T⁻¹] := (sourceAlgebra R).toModule
local instance (priority := 2000) : SMul R[X] R[T;T⁻¹] := (sourceAlgebra R).toSMul

private theorem sourceAlgebra_X : algebraMap R[X] R[T;T⁻¹] X = sourceJ R := by
  change sourceMap R X = _
  exact aeval_X _

private theorem sourceAlgebra_C (a : R) :
    algebraMap R[X] R[T;T⁻¹] (C a) = LaurentPolynomial.C a := by
  change sourceMap R (C a) = _
  exact aeval_C _ _

/-- The monic equation for `T`, over the `j` line. -/
noncomputable def quartic : R[X][X] :=
  (X + C (27 : R[X])) * (X + C (243 : R[X])) ^ 3 - C (X : R[X]) * X ^ 3

private theorem quartic_monic [Nontrivial R] : (quartic R).Monic := by
  apply Monic.sub_of_left
  · exact ((monic_X_add_C _).mul ((monic_X_add_C _).pow _))
  · apply degree_lt_degree
    rw [Monic.natDegree_mul (monic_X_add_C _) ((monic_X_add_C _).pow _),
      (monic_X_add_C _).natDegree_pow]
    simp only [natDegree_X_add_C]
    have h : (C (X : R[X]) * X ^ 3).natDegree ≤
        (C (X : R[X])).natDegree + (X ^ 3 : R[X][X]).natDegree := natDegree_mul_le
    rw [natDegree_C, natDegree_X_pow, zero_add] at h
    exact h.trans_lt (by decide)

private theorem quartic_eval : aeval (LaurentPolynomial.T 1 : R[T;T⁻¹]) (quartic R) = 0 := by
  rw [quartic, map_sub, map_mul, map_add, map_pow, map_add, aeval_X, aeval_C, aeval_C,
    map_mul, aeval_C, map_pow, aeval_X, sourceAlgebra_X]
  simp only [map_ofNat, sourceJ, LaurentPolynomial.T_pow, LaurentPolynomial.mul_T_assoc]
  norm_num

private theorem quartic_expand : quartic R =
    X ^ 4 + C (756 - (X : R[X])) * X ^ 3 + C 196830 * X ^ 2 + C 19131876 * X + 387420489 := by
  simp only [quartic, map_ofNat, map_sub]
  ring

private theorem quartic_inv_relation :
    (387420489 : R[T;T⁻¹]) * LaurentPolynomial.T (-1) =
      -((LaurentPolynomial.T 1 : R[T;T⁻¹]) ^ 3 +
        ((756 : R[T;T⁻¹]) - sourceJ R) * LaurentPolynomial.T 1 ^ 2 +
        196830 * LaurentPolynomial.T 1 + 19131876) := by
  have h := congrArg (· * LaurentPolynomial.T (-1)) (quartic_eval R)
  rw [quartic_expand] at h
  simp only [map_add, map_mul, map_sub, map_ofNat, map_pow, aeval_X, aeval_C,
    sourceAlgebra_X, zero_mul, add_mul, LaurentPolynomial.T_pow,
    LaurentPolynomial.mul_T_assoc, ← LaurentPolynomial.T_add] at h
  norm_num at h ⊢
  linear_combination h

/-- Evaluation at `T` of the root of the source quartic. -/
noncomputable def fromQuartic : AdjoinRoot (quartic R) →ₐ[R[X]] R[T;T⁻¹] :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId _ _) (LaurentPolynomial.T 1) (quartic_eval R)

private theorem fromQuartic_surjective (h3 : IsUnit (3 : R)) :
    Function.Surjective (fromQuartic R) := by
  let S := (fromQuartic R).range
  have hT : LaurentPolynomial.T 1 ∈ S :=
    ⟨AdjoinRoot.root _, AdjoinRoot.liftAlgHom_root _ _ _ _⟩
  have hJ : sourceJ R ∈ S := sourceAlgebra_X R ▸ S.algebraMap_mem X
  have hC (r : R) : LaurentPolynomial.C r ∈ S := sourceAlgebra_C R r ▸ S.algebraMap_mem (C r)
  have hInv : LaurentPolynomial.T (-1) ∈ S := by
    have hu : IsUnit (387420489 : R) := by
      convert h3.pow 18 using 1
      norm_num
    obtain ⟨u, hu⟩ := hu
    have hLt : (387420489 : R[T;T⁻¹]) = (LaurentPolynomial.C (u : R)) := by rw [hu, map_ofNat]
    have hmul : LaurentPolynomial.C (↑u⁻¹ : R) * LaurentPolynomial.C (↑u : R) = 1 := by
      rw [← map_mul, Units.inv_mul, map_one]
    have he : LaurentPolynomial.T (-1) = LaurentPolynomial.C (↑u⁻¹ : R) *
        ((387420489 : R[T;T⁻¹]) * LaurentPolynomial.T (-1)) := by
      rw [← mul_assoc, hLt, hmul, one_mul]
    rw [he, quartic_inv_relation]
    exact S.mul_mem (hC _) (S.neg_mem (S.add_mem (S.add_mem (S.add_mem (S.pow_mem hT _)
      (S.mul_mem (S.sub_mem (S.natCast_mem _) hJ) (S.pow_mem hT _)))
      (S.mul_mem (S.natCast_mem _) hT)) (S.natCast_mem _)))
  intro f
  change f ∈ S
  induction f using LaurentPolynomial.induction_on with
  | h_C a => exact hC a
  | h_add hp hq => exact S.add_mem hp hq
  | h_C_mul_T n a h =>
    rw [LaurentPolynomial.T_add, ← mul_assoc]; exact S.mul_mem h hT
  | h_C_mul_T_Z n a h =>
    rw [sub_eq_add_neg, LaurentPolynomial.T_add, ← mul_assoc]; exact S.mul_mem h hInv

/-- The preimage of the affine `j`-line is finite over that line if 3 is a unit. -/
theorem finite_sourceAlgebra [Nontrivial R] (h3 : IsUnit (3 : R)) :
    Module.Finite R[X] R[T;T⁻¹] := by
  let := (quartic_monic R).finite_adjoinRoot
  let f : AdjoinRoot (quartic R) →ₗ[R[X]] R[T;T⁻¹] := (fromQuartic R).toLinearMap
  have hf : Function.Surjective f := fromQuartic_surjective R h3
  exact Module.Finite.of_surjective f hf

/-- The same source map into the rational function field of the Laurent chart. -/
@[instance_reducible] noncomputable def sourceFractionAlgebra :
    Algebra R[X] (FractionRing R[T;T⁻¹]) :=
  ((algebraMap R[T;T⁻¹] (FractionRing R[T;T⁻¹])).comp
    (algebraMap R[X] R[T;T⁻¹])).toAlgebra

attribute [local instance] sourceFractionAlgebra

local instance (priority := 2000) : SMul R[X] (FractionRing R[T;T⁻¹]) :=
  (sourceFractionAlgebra R).toSMul

local instance (priority := 2000) : SMul R[T;T⁻¹] (FractionRing R[T;T⁻¹]) :=
  (inferInstance : Algebra R[T;T⁻¹] (FractionRing R[T;T⁻¹])).toSMul

local instance : IsScalarTower R[X] R[T;T⁻¹] (FractionRing R[T;T⁻¹]) := by
  apply IsScalarTower.of_algebraMap_eq'
  rfl

/-- The affine Laurent chart is the integral closure of the source line in its own
rational function field, over an integrally closed domain where 3 is a unit. -/
theorem isIntegralClosure_sourceAlgebra [IsDomain R] [IsIntegrallyClosed R]
    (h3 : IsUnit (3 : R)) : IsIntegralClosure R[T;T⁻¹] R[X] (FractionRing R[T;T⁻¹]) := by
  let := finite_sourceAlgebra R h3
  let := isIntegrallyClosed_laurent R
  let := Algebra.IsIntegral.of_finite R[X] R[T;T⁻¹]
  exact IsIntegralClosure.of_isIntegrallyClosed _ _ _

section TwoLocal

/-- The ideal cutting out characteristic two in the integers. -/
def twoPrime : Ideal ℤ := Ideal.span {(2 : ℤ)}

instance : twoPrime.IsPrime := Ideal.isPrime_span_singleton_of_prime Int.prime_two

/-- The localization of the integers at the prime ideal `(2)`. -/
abbrev TwoLocal := Localization.AtPrime twoPrime

private theorem three_isUnit : IsUnit (3 : TwoLocal) := by
  rw [← show algebraMap ℤ TwoLocal (3 : ℤ) = 3 by norm_num,
    IsLocalization.AtPrime.isUnit_to_map_iff TwoLocal twoPrime]
  change (3 : ℤ) ∉ twoPrime
  simpa only [twoPrime, Ideal.mem_span_singleton] using (by decide : ¬ (2 : ℤ) ∣ 3)

/-- The Laurent chart is finite over the affine source line at 2. -/
theorem finite_twoLocal_source : Module.Finite TwoLocal[X] TwoLocal[T;T⁻¹] :=
  finite_sourceAlgebra _ three_isUnit

/-- The affine normalization of the `j`-line at 2 inside the Laurent chart's fraction field. -/
theorem isIntegralClosure_twoLocal_source :
    IsIntegralClosure TwoLocal[T;T⁻¹] TwoLocal[X] (FractionRing TwoLocal[T;T⁻¹]) := by
  have : IsIntegrallyClosed TwoLocal := isIntegrallyClosed_of_isLocalization _
    twoPrime.primeCompl twoPrime.primeCompl_le_nonZeroDivisors
  exact isIntegralClosure_sourceAlgebra _ three_isUnit

/-- Reduction of an integer fraction with odd denominator to characteristic two. -/
noncomputable def twoLocalReduction : TwoLocal →+* ZMod 2 :=
  IsLocalization.lift (M := twoPrime.primeCompl) (g := Int.castRingHom (ZMod 2)) fun z ↦ by
    apply isUnit_iff_ne_zero.mpr
    intro hz
    apply z.property
    exact Ideal.mem_span_singleton.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz)

private theorem twoLocalReduction_int (z : ℤ) : twoLocalReduction (algebraMap ℤ TwoLocal z) = z :=
  IsLocalization.lift_eq _ _

/-- The reduction map onto the prime field is surjective. -/
theorem surjective_twoLocalReduction : Function.Surjective twoLocalReduction := by
  intro x
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x
  exact ⟨algebraMap ℤ TwoLocal z, twoLocalReduction_int z⟩

/-- The residue map has kernel generated by 2. -/
theorem ker_twoLocalReduction : RingHom.ker twoLocalReduction = Ideal.span {(2 : TwoLocal)} := by
  apply le_antisymm
  · intro x hx
    obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective twoPrime.primeCompl x
    have hc := IsLocalization.mk'_spec TwoLocal a b
    have ha : twoLocalReduction (algebraMap ℤ TwoLocal a) = 0 := by
      rw [← hc, map_mul, RingHom.mem_ker.mp hx, zero_mul]
    rw [twoLocalReduction_int, ZMod.intCast_zmod_eq_zero_iff_dvd] at ha
    obtain ⟨c, rfl⟩ := ha
    have hmem : algebraMap ℤ TwoLocal ((2 : ℤ) * c) ∈ Ideal.span {(2 : TwoLocal)} := by
      rw [map_mul, map_ofNat]
      exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
    simp only [Nat.cast_ofNat] at hc
    change IsLocalization.mk' TwoLocal ((2 : ℤ) * c) b ∈ _
    rw [← hc] at hmem
    obtain ⟨u, hu⟩ := IsLocalization.map_units TwoLocal b
    rw [← hu] at hmem
    simpa only [mul_assoc, Units.mul_inv, mul_one] using
      (Ideal.mul_mem_right (↑u⁻¹ : TwoLocal) _ hmem)
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    apply RingHom.mem_ker.mpr
    rw [← show algebraMap ℤ TwoLocal (2 : ℤ) = 2 by norm_num, twoLocalReduction_int]
    decide +kernel

/-- The affine `j`-line and Laurent chart reduce by applying the residue map to coefficients. -/
theorem sourceMap_reduction :
    (AddMonoidAlgebra.mapRingHom ℤ twoLocalReduction).comp (sourceMap TwoLocal).toRingHom =
      (sourceMap (ZMod 2)).toRingHom.comp (Polynomial.mapRingHom twoLocalReduction) := by
  apply Polynomial.ringHom_ext
  · intro a
    change AddMonoidAlgebra.mapRingHom ℤ twoLocalReduction (aeval (sourceJ TwoLocal) (C a)) =
      aeval (sourceJ (ZMod 2)) ((C a).map twoLocalReduction)
    simp only [aeval_C, Polynomial.map_C]
    exact AddMonoidAlgebra.mapRingHom_single ..
  · change AddMonoidAlgebra.mapRingHom ℤ twoLocalReduction (aeval (sourceJ TwoLocal) X) =
      aeval (sourceJ (ZMod 2)) ((X : TwoLocal[X]).map twoLocalReduction)
    simp only [aeval_X, Polynomial.map_X, sourceJ, map_add, map_mul, map_pow, map_ofNat,
      LaurentPolynomial.T, AddMonoidAlgebra.mapRingHom_single, map_one]

/-- In the characteristic-two fibre the source function is `(T+1)⁴/T³`. -/
theorem sourceJ_modTwo : sourceJ (ZMod 2) =
    (LaurentPolynomial.T 1 + 1) ^ 4 * LaurentPolynomial.T (-3) := by
  have h27 : (27 : (ZMod 2)[T;T⁻¹]) = 1 := by
    simpa only [map_ofNat, map_one] using congrArg (LaurentPolynomial.C : ZMod 2 →+* _)
      (show (27 : ZMod 2) = 1 by decide +kernel)
  have h243 : (243 : (ZMod 2)[T;T⁻¹]) = 1 := by
    simpa only [map_ofNat, map_one] using congrArg (LaurentPolynomial.C : ZMod 2 →+* _)
      (show (243 : ZMod 2) = 1 by decide +kernel)
  rw [sourceJ, h27, h243]
  ring

local instance : Algebra TwoLocal (ZMod 2) := twoLocalReduction.toAlgebra

/-- The scalar extension of the Laurent chart to the residue field. -/
noncomputable def twoLocalChartBaseChange :
    (ZMod 2 ⊗[TwoLocal] TwoLocal[T;T⁻¹]) ≃ₐ[ZMod 2] (ZMod 2)[T;T⁻¹] :=
  AddMonoidAlgebra.scalarTensorEquiv TwoLocal (ZMod 2)

/-- The scalar extension of the affine `j`-line to the residue field. -/
noncomputable def twoLocalLineBaseChange :
    (ZMod 2 ⊗[TwoLocal] TwoLocal[X]) ≃ₐ[ZMod 2] (ZMod 2)[X] :=
  AddMonoidAlgebra.scalarTensorEquiv TwoLocal (ZMod 2)

/-- Base change of the explicit source map is the source map in characteristic two. -/
theorem twoLocalSourceBaseChange :
    twoLocalChartBaseChange.toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id (ZMod 2) (ZMod 2)) (sourceMap TwoLocal)) =
      ((sourceMap (ZMod 2)).comp twoLocalLineBaseChange.toAlgHom) := by
  apply Algebra.TensorProduct.ext
  · exact Subsingleton.elim _ _
  · apply AlgHom.ext
    intro p
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgHom.restrictScalars_apply,
      Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      twoLocalChartBaseChange, twoLocalLineBaseChange, AddMonoidAlgebra.scalarTensorEquiv_tmul,
      one_smul]
    have hp : (AddMonoidAlgebra.mapAlgHom ℕ (Algebra.ofId TwoLocal (ZMod 2)) p : (ZMod 2)[X]) =
        p.map twoLocalReduction := by
      apply AddMonoidAlgebra.ext
      apply Finsupp.ext
      intro n
      rw [Polynomial.coeff_map]
      exact AddMonoidAlgebra.coeff_mapAlgHom ..
    rw [hp]
    exact DFunLike.congr_fun sourceMap_reduction p

/-- The canonical embedding of the 2-local coefficient ring into the rationals. -/
noncomputable def twoLocalToRat : TwoLocal →+* ℚ :=
  IsLocalization.lift (M := twoPrime.primeCompl) (g := Int.castRingHom ℚ) fun z ↦ by
    apply isUnit_iff_ne_zero.mpr
    change (↑(z : ℤ) : ℚ) ≠ 0
    exact_mod_cast (fun hz : (z : ℤ) = 0 ↦ z.property (hz ▸ twoPrime.zero_mem))

private theorem twoLocalToRat_injective : Function.Injective twoLocalToRat := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective twoPrime.primeCompl x
  have hc := IsLocalization.mk'_spec TwoLocal a b
  have hn : twoLocalToRat (algebraMap ℤ TwoLocal a) = 0 := by
    rw [← hc, map_mul]
    simp only [hx, zero_mul]
  rw [show twoLocalToRat (algebraMap ℤ TwoLocal a) = (a : ℚ) from IsLocalization.lift_eq _ _] at hn
  have ha : a = 0 := by exact_mod_cast hn
  simp [ha]

private noncomputable def ratVariable : (RatFunc ℚ)ˣ :=
  Units.mk0 RatFunc.X RatFunc.X_ne_zero

/-- The ordinary evaluation of the Laurent chart inside `ℚ(T)`. -/
noncomputable def chartToRatFunc : TwoLocal[T;T⁻¹] →+* RatFunc ℚ :=
  LaurentPolynomial.eval₂ (RatFunc.C.comp twoLocalToRat) ratVariable

/-- Evaluation of the Laurent chart in the rational function field is injective. -/
theorem chartToRatFunc_injective : Function.Injective chartToRatFunc := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  induction f using LaurentPolynomial.induction_on_mul_T with
  | mul_T p n =>
    have h := hf
    rw [chartToRatFunc, map_mul, LaurentPolynomial.eval₂_toLaurent,
      LaurentPolynomial.eval₂_T_neg_n, ← eval₂_map] at h
    have hne : ((↑ratVariable⁻¹ : RatFunc ℚ) ^ n) ≠ 0 := pow_ne_zero _ (Units.ne_zero _)
    have hz := (mul_eq_zero.mp h).resolve_right hne
    have e : eval₂RingHom RatFunc.C RatFunc.X = algebraMap ℚ[X] (RatFunc ℚ) := by
      apply Polynomial.ringHom_ext
      · intro a
        rw [coe_eval₂RingHom, eval₂_C, RatFunc.algebraMap_C]
      · rw [coe_eval₂RingHom, eval₂_X, RatFunc.algebraMap_X]
    change eval₂RingHom RatFunc.C RatFunc.X (p.map twoLocalToRat) = 0 at hz
    rw [e] at hz
    have h0 : p.map twoLocalToRat = 0 :=
      (IsFractionRing.injective ℚ[X] (RatFunc ℚ)) (by simpa using hz)
    have hp := (Polynomial.map_eq_zero_iff twoLocalToRat_injective).mp h0
    simp [hp]

private noncomputable def fractionToRatFunc : FractionRing TwoLocal[T;T⁻¹] →+* RatFunc ℚ :=
  IsFractionRing.lift chartToRatFunc_injective

private theorem fractionToRatFunc_surjective : Function.Surjective fractionToRatFunc := by
  let E := fractionToRatFunc.fieldRange
  have hT : RatFunc.X ∈ E := by
    refine ⟨algebraMap TwoLocal[T;T⁻¹] _ (LaurentPolynomial.T 1), ?_⟩
    rw [fractionToRatFunc, IsFractionRing.lift_algebraMap, chartToRatFunc,
      LaurentPolynomial.eval₂_T, zpow_one]
    rfl
  have hp (p : ℚ[X]) : algebraMap ℚ[X] (RatFunc ℚ) p ∈ E := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact E.add_mem hp hq
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
      have hc : RatFunc.C a ∈ E := by
        rw [show RatFunc.C a = (a.num : RatFunc ℚ) / (a.den : RatFunc ℚ) from
          (congrArg RatFunc.C (Rat.num_div_den a).symm).trans (by
            rw [map_div₀, map_intCast, map_natCast])]
        exact E.div_mem (E.intCast_mem _) (by
          simpa only [Int.cast_natCast] using E.intCast_mem (a.den : ℤ))
      exact E.mul_mem hc (E.pow_mem hT n)
  intro x
  change x ∈ E
  obtain ⟨p, q, _, rfl⟩ := IsFractionRing.div_surjective ℚ[X] x
  exact E.div_mem (hp p) (hp q)

/-- The fraction field of the 2-local Laurent chart is the rational function field `ℚ(T)`. -/
noncomputable def twoLocalFractionEquiv : FractionRing TwoLocal[T;T⁻¹] ≃+* RatFunc ℚ :=
  RingEquiv.ofBijective fractionToRatFunc
    ⟨RingHom.injective _, fractionToRatFunc_surjective⟩

/-- Under the function-field identification the affine source formula is the rational function
`(T + 27) (T + 243)³ / T³`. -/
theorem twoLocalFractionEquiv_sourceJ :
    twoLocalFractionEquiv (algebraMap TwoLocal[T;T⁻¹] _ (sourceJ TwoLocal)) =
      (RatFunc.X + 27) * (RatFunc.X + 243) ^ 3 / (RatFunc.X : RatFunc ℚ) ^ 3 := by
  change fractionToRatFunc _ = _
  rw [fractionToRatFunc, IsFractionRing.lift_algebraMap, chartToRatFunc, sourceJ]
  simp only [map_mul, map_add, map_pow, map_ofNat, LaurentPolynomial.eval₂_T,
    Units.val_zpow_eq_zpow_val, ratVariable, Units.val_mk0, zpow_one, div_eq_mul_inv]
  rw [show (-3 : ℤ) = -(3 : ℤ) by rfl, zpow_neg]
  rfl

/-- Pullback from the 2-local affine source line into `ℚ(T)`. -/
noncomputable def sourceLineToRatFunc : TwoLocal[X] →+* RatFunc ℚ :=
  chartToRatFunc.comp (sourceMap TwoLocal).toRingHom

/-- The image of the source coordinate `j` inside `ℚ(T)`. -/
theorem sourceLineToRatFunc_X :
    sourceLineToRatFunc X =
      (RatFunc.X + 27) * (RatFunc.X + 243) ^ 3 / (RatFunc.X : RatFunc ℚ) ^ 3 := by
  change chartToRatFunc (aeval (sourceJ TwoLocal) X) = _
  rw [aeval_X]
  exact (IsFractionRing.lift_algebraMap chartToRatFunc_injective (sourceJ TwoLocal)).symm.trans
    twoLocalFractionEquiv_sourceJ

local instance (priority := 2000) : Algebra ℚ (RatFunc ℚ) := RatFunc.instAlgebraOfPolynomial ℚ ℚ

private theorem sourceLineToRatFunc_X_transcendental :
    Transcendental ℚ (sourceLineToRatFunc X) := by
  apply RatFunc.transcendental_of_ne_C
  rintro ⟨c, hc⟩
  rw [sourceLineToRatFunc_X, div_eq_iff (pow_ne_zero _ RatFunc.X_ne_zero)] at hc
  have he : (X + C (27 : ℚ)) * (X + C (243 : ℚ)) ^ 3 = C c * X ^ 3 := by
    apply IsFractionRing.injective ℚ[X] (RatFunc ℚ)
    simpa only [map_mul, map_pow, map_add, RatFunc.algebraMap_X, RatFunc.algebraMap_C,
      RatFunc.C, map_ofNat] using hc
  have hmonic : ((X + C (27 : ℚ)) * (X + C (243 : ℚ)) ^ 3).Monic :=
    (monic_X_add_C _).mul ((monic_X_add_C _).pow _)
  have hdeg : ((X + C (27 : ℚ)) * (X + C (243 : ℚ)) ^ 3).natDegree = 4 := by
    rw [Monic.natDegree_mul (monic_X_add_C _) ((monic_X_add_C _).pow _),
      (monic_X_add_C _).natDegree_pow, natDegree_X_add_C, natDegree_X_add_C]
  have hcoeff := hmonic.coeff_natDegree
  rw [hdeg, he, coeff_C_mul_X_pow] at hcoeff
  norm_num at hcoeff

/-- The affine source map embeds the `j`-line into the actual target function field. -/
theorem sourceLineToRatFunc_injective : Function.Injective sourceLineToRatFunc := by
  have he : sourceLineToRatFunc =
      (aeval (sourceLineToRatFunc X) : ℚ[X] →ₐ[ℚ] RatFunc ℚ).toRingHom.comp
        (Polynomial.mapRingHom twoLocalToRat) := by
    apply Polynomial.ringHom_ext
    · intro a
      change chartToRatFunc (aeval (sourceJ TwoLocal) (C a)) =
        aeval (sourceLineToRatFunc X) ((C a).map twoLocalToRat)
      rw [aeval_C, Polynomial.map_C, aeval_C, chartToRatFunc]
      change LaurentPolynomial.eval₂ (RatFunc.C.comp twoLocalToRat) ratVariable
        (LaurentPolynomial.C a) = _
      rw [LaurentPolynomial.eval₂_C]
      rfl
    · change sourceLineToRatFunc X = aeval (sourceLineToRatFunc X) (X.map twoLocalToRat)
      rw [Polynomial.map_X, aeval_X]
  rw [he]
  exact (transcendental_iff_injective.mp sourceLineToRatFunc_X_transcendental).comp
    (Polynomial.map_injective _ twoLocalToRat_injective)

/-- The source function-field embedding obtained by extending the actual pullback from
the affine `j`-line. -/
noncomputable def sourceFunctionFieldEmbedding : FractionRing TwoLocal[X] →+* RatFunc ℚ :=
  IsFractionRing.lift sourceLineToRatFunc_injective

/-- The fraction-field pullback is injective. -/
theorem sourceFunctionFieldEmbedding_injective : Function.Injective sourceFunctionFieldEmbedding :=
  RingHom.injective _

/-- The field embedding extends the affine pullback on every polynomial in `j`. -/
theorem sourceFunctionFieldEmbedding_algebraMap (p : TwoLocal[X]) :
    sourceFunctionFieldEmbedding (algebraMap TwoLocal[X] _ p) = sourceLineToRatFunc p :=
  IsFractionRing.lift_algebraMap sourceLineToRatFunc_injective p

local instance : Algebra TwoLocal[T;T⁻¹] (RatFunc ℚ) := chartToRatFunc.toAlgebra

local instance : Algebra TwoLocal[X] (RatFunc ℚ) :=
  sourceLineToRatFunc.toAlgebra

local instance : IsScalarTower TwoLocal[X] TwoLocal[T;T⁻¹] (RatFunc ℚ) := by
  apply IsScalarTower.of_algebraMap_eq'
  rfl

/-- The rational function field is the fraction field of the two-local Laurent chart. -/
theorem isFractionRing_twoLocalChart_ratFunc :
    letI := chartToRatFunc.toAlgebra
    IsFractionRing TwoLocal[T;T⁻¹] (RatFunc ℚ) := by
  apply IsFractionRing.of_algEquiv (K := FractionRing TwoLocal[T;T⁻¹])
  exact AlgEquiv.ofCommutes twoLocalFractionEquiv (IsFractionRing.lift_algebraMap
    chartToRatFunc_injective)

/-- The affine normalization at 2 inside the explicit rational function field `ℚ(T)`. -/
theorem isIntegralClosure_twoLocal_source_ratFunc :
    IsIntegralClosure TwoLocal[T;T⁻¹] TwoLocal[X] (RatFunc ℚ) := by
  let := isFractionRing_twoLocalChart_ratFunc
  let := finite_twoLocal_source
  have : IsIntegrallyClosed TwoLocal := isIntegrallyClosed_of_isLocalization _
    twoPrime.primeCompl twoPrime.primeCompl_le_nonZeroDivisors
  let := isIntegrallyClosed_laurent TwoLocal
  let := Algebra.IsIntegral.of_finite TwoLocal[X] TwoLocal[T;T⁻¹]
  exact IsIntegralClosure.of_isIntegrallyClosed _ _ _

/-- The special-fibre source rational map has coprime numerator of degree four and denominator
of degree three. -/
theorem charTwoSource_coprime_degree :
    let t : (ZMod 2)[X] := X
    IsCoprime ((t + 1) ^ 4) (t ^ 3) ∧ ((t + 1) ^ 4).natDegree = 4 ∧ (t ^ 3).natDegree = 3 := by
  dsimp only
  have h : IsCoprime ((X : (ZMod 2)[X]) + 1) X := ⟨1, -1, by ring⟩
  have hmonic : ((X : (ZMod 2)[X]) + 1).Monic := by simpa using monic_X_add_C (1 : ZMod 2)
  have hdeg : ((X : (ZMod 2)[X]) + 1).natDegree = 1 := by
    simpa only [map_one] using natDegree_X_add_C (1 : ZMod 2)
  exact ⟨h.pow, by rw [hmonic.natDegree_pow, hdeg, Nat.mul_one], natDegree_X_pow _⟩

end TwoLocal

end

end LevelThreeAffine
end NewmanParity
