module

public import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
public import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.FieldSimp

/-!
# The level-one clearing form `H(j) Δ^h`

For `h = H.natDegree`, the product is a holomorphic modular form of weight `12h`.
Its expression in `E₄` and `Δ` gives constant Fourier coefficient `1` when `H`
is monic. This is the clearing factor used in Ono's coefficient bound.
-/

public section

namespace NewmanParity

open Polynomial UpperHalfPlane EisensteinSeries
open scoped MatrixGroups BigOperators

private noncomputable abbrev deltaForm : ModularForm 𝒮ℒ 12 := CuspForm.discriminant

private noncomputable def clearTerm (n : ℕ) (i : Fin (n + 1)) : ModularForm 𝒮ℒ (12 * n) :=
  ModularForm.mcast (by
    push_cast [Nat.cast_sub (show i.val ≤ n from Nat.le_of_lt_succ i.isLt)]
    ring) <|
    (ModularForm.E₄.pow (3 * i.val)).mul (deltaForm.pow (n - i.val))

/-- The level-one weight-`12h` form obtained by clearing `H(j)` with `Δ^h`. -/
noncomputable def polynomialClearingForm (H : ℂ[X]) : ModularForm 𝒮ℒ (12 * H.natDegree) :=
  ∑ i : Fin (H.natDegree + 1), H.coeff i.val • clearTerm H.natDegree i

private theorem clearTerm_apply (n : ℕ) (i : Fin (n + 1)) (z : ℍ) :
    clearTerm n i z =
      ModularForm.E₄ z ^ (3 * i.val) * ModularForm.discriminant z ^ (n - i.val) := by
  simp only [clearTerm, ModularForm.mcast_apply, ModularForm.coe_mul, ModularForm.coe_pow,
    Pi.mul_apply, Pi.pow_apply]
  rfl

/-- On the upper half-plane the clearing form is exactly `H(j(z)) Δ(z)^h`. -/
theorem polynomialClearingForm_apply (H : ℂ[X]) (z : ℍ) :
    polynomialClearingForm H z =
      H.eval (ModularForm.E₄ z ^ 3 / ModularForm.discriminant z) *
        ModularForm.discriminant z ^ H.natDegree := by
  let e : ModularForm 𝒮ℒ (12 * H.natDegree) →+ ℂ :=
    { toFun := fun F ↦ F z
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  change e (polynomialClearingForm H) = _
  rw [polynomialClearingForm, map_sum]
  have hEval (x : ℂ) : H.eval x = ∑ i ∈ Finset.range (H.natDegree + 1), H.coeff i * x ^ i := by
    simpa using (Polynomial.eval₂_eq_sum_range (p := H) (f := RingHom.id ℂ) (x := x))
  rw [hEval, ← Fin.sum_univ_eq_sum_range, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  change H.coeff i.val * clearTerm H.natDegree i z = _
  rw [clearTerm_apply]
  have hi : i.val ≤ H.natDegree := Nat.le_of_lt_succ i.isLt
  have hΔ := ModularForm.discriminant_ne_zero z
  have hpow : ModularForm.discriminant z ^ H.natDegree =
      ModularForm.discriminant z ^ i.val * ModularForm.discriminant z ^ (H.natDegree - i.val) := by
    rw [← pow_add, Nat.add_sub_of_le hi]
  rw [div_pow, ← pow_mul, hpow]
  field_simp

private theorem constantCoeff_deltaForm : (qExpansion 1 deltaForm).constantCoeff = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]
  exact (ModularForm.isCuspForm_iff_coeffZero_eq_zero deltaForm).mp ⟨CuspForm.discriminant, rfl⟩

private theorem constantCoeff_E₄ : (qExpansion 1 ModularForm.E₄).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]
  exact E_qExpansion_coeff_zero _ ⟨2, rfl⟩

private theorem qExpansion_clearTerm (n : ℕ) (i : Fin (n + 1)) :
    qExpansion 1 (clearTerm n i) =
      (qExpansion 1 ModularForm.E₄) ^ (3 * i.val) *
        (qExpansion 1 deltaForm) ^ (n - i.val) := by
  simp only [clearTerm, ModularForm.qExpansion_mcast,
    ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]

/-- The full width-one expansion of the clearing form in terms of the two generator expansions. -/
theorem qExpansion_polynomialClearingForm (H : ℂ[X]) :
    qExpansion 1 (polynomialClearingForm H) =
      ∑ i ∈ Finset.range (H.natDegree + 1), PowerSeries.C (H.coeff i) *
        (qExpansion 1 ModularForm.E₄) ^ (3 * i) *
          (qExpansion 1 ModularForm.discriminant) ^ (H.natDegree - i) := by
  let e := ModularForm.qExpansionAddHom one_pos one_mem_strictPeriods_SL (12 * H.natDegree)
  change e (polynomialClearingForm H) = _
  rw [polynomialClearingForm, map_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change qExpansion 1 (H.coeff i.val • clearTerm H.natDegree i) = _
  rw [ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL, qExpansion_clearTerm,
    PowerSeries.smul_eq_C_mul, mul_assoc]
  rfl

/-- The clearing form has constant Fourier coefficient equal to the leading coefficient of `H`. -/
theorem constantCoeff_qExpansion_polynomialClearingForm (H : ℂ[X]) :
    (qExpansion 1 (polynomialClearingForm H)).constantCoeff = H.leadingCoeff := by
  let c := (PowerSeries.constantCoeff (R := ℂ)).toAddMonoidHom.comp
    (ModularForm.qExpansionAddHom one_pos one_mem_strictPeriods_SL (12 * H.natDegree))
  change c (polynomialClearingForm H) = _
  rw [polynomialClearingForm, map_sum]
  have hterm (i : Fin (H.natDegree + 1)) :
      c (H.coeff i.val • clearTerm H.natDegree i) =
      if i = Fin.last H.natDegree then H.leadingCoeff else 0 := by
    change (qExpansion 1 (H.coeff i.val • clearTerm H.natDegree i)).constantCoeff = _
    rw [ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL, qExpansion_clearTerm]
    simp only [PowerSeries.constantCoeff_smul, map_mul, map_pow,
      constantCoeff_E₄, constantCoeff_deltaForm, one_pow, one_mul, smul_eq_mul]
    split_ifs with hlast
    · subst i
      simp
    · have hle : i.val ≤ H.natDegree := Nat.le_of_lt_succ i.isLt
      have hne : i.val ≠ H.natDegree := fun he ↦ hlast (Fin.ext he)
      have hdiff : H.natDegree - i.val ≠ 0 := by omega
      simp [zero_pow hdiff]
  simp_rw [hterm]
  simp

/-- For monic `H`, the clearing factor is a unit at the cusp with constant coefficient one. -/
theorem constantCoeff_qExpansion_polynomialClearingForm_monic {H : ℂ[X]} (hH : H.Monic) :
    (qExpansion 1 (polynomialClearingForm H)).constantCoeff = 1 :=
  (constantCoeff_qExpansion_polynomialClearingForm H).trans hH

end NewmanParity
