import NewmanParity.AdmissibilityEta
import NewmanParity.CMEdgeTrace
import NewmanParity.CMTraceSturm
import NewmanParity.DiscriminantDilateEquation
import NewmanParity.LaurentOrder
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Polynomial.ScaleRoots

/-!
# Nonvanishing of the square-free trace comparison

The Artin–Schreier image of the divisor sum is integral over the ring of
rational functions of `t` with denominators powers of `1+t`. The logarithmic
derivative has a simple pole at an actual horizontal CM residue, so its
Artin–Schreier image has a double pole there and is not integral over this ring.
-/

namespace NewmanParity

open NumberField Polynomial
open scoped BigOperators LaurentSeries

noncomputable section

private abbrev F := ZMod 2
private abbrev L := LaurentSeries F
private abbrev t : L := levelThreeT F
private abbrev s : F[X] := 1 + X
private abbrev A := Localization.Away s
private abbrev S := Submonoid.powers s
private abbrev j : F[X] →+* A := algebraMap _ _
private abbrev E : F[X] →+* L := eval₂RingHom HahnSeries.C t
private abbrev Q : PowerSeries F →+* L := HahnSeries.ofPowerSeries ℤ F

private theorem E_injective : Function.Injective E := by
  have ht : t ≠ 0 := by
    intro h
    have ho := order_levelThreeT F
    change t.order = -1 at ho
    rw [h, HahnSeries.order_zero] at ho
    omega
  have ho : t.orderTop = ((-1 : ℤ) : WithTop ℤ) := by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero ht, order_levelThreeT]
  exact (injective_iff_map_eq_zero E).mpr fun p hp ↦ by
    by_contra h
    exact eval₂_ne_zero_of_orderTop_eq_neg_one ho h hp

private theorem E_s_ne_zero : E s ≠ 0 := by
  rw [← map_zero E]
  apply E_injective.ne
  intro h
  have hc := congrArg (fun p : F[X] ↦ p.coeff 1) h
  simp only [s, coeff_add, coeff_one, coeff_X, ite_eq_right (by decide : (1 : ℕ) ≠ 0),
    ite_eq_left rfl, zero_add, coeff_zero] at hc
  exact one_ne_zero hc

private def cuspEval : A →+* L :=
  IsLocalization.Away.lift s (g := E) (isUnit_iff_ne_zero.mpr E_s_ne_zero)

private theorem cuspEval_algebraMap (p : F[X]) : cuspEval (j p) = E p :=
  IsLocalization.Away.lift_eq s _ p

private theorem cuspEval_injective : Function.Injective cuspEval := by
  apply (IsLocalization.injective_iff_map_algebraMap_eq S cuspEval).mpr
  intro x y
  rw [cuspEval_algebraMap, cuspEval_algebraMap, E_injective.eq_iff]
  exact ⟨fun h ↦ E_injective (by simpa only [cuspEval_algebraMap] using congrArg cuspEval h),
    fun h ↦ congrArg j h⟩

private def deltaInLocalization : A :=
  IsLocalization.mk' (M := S) A (X ^ 3) ⟨s ^ 4, ⟨4, rfl⟩⟩

private theorem eval_deltaInLocalization : cuspEval deltaInLocalization = Q (deltaSeries F) := by
  have h : deltaInLocalization * j (s ^ 4) = j (X ^ 3) :=
    IsLocalization.mk'_spec (M := S) A (X ^ 3) ⟨s ^ 4, ⟨4, rfl⟩⟩
  have h' := congrArg cuspEval h
  rw [map_mul, cuspEval_algebraMap, cuspEval_algebraMap, map_pow, map_pow] at h'
  have hδ := oddSquareTheta_levelThreeT_identities.1
  rw [oddSquareTheta_eq_X_mul_etaProduct_pow_twentyfour] at hδ
  change Q (deltaSeries F) = t ^ 3 / (1 + t) ^ 4 at hδ
  have hs : E s = 1 + t := by simp [E]
  have hx : E (X : F[X]) = t := eval₂_X _ _
  rw [hδ, ← hs, eq_div_iff (pow_ne_zero 4 E_s_ne_zero), ← hx]
  exact h'

private theorem eval₂_cuspEval_C (B : F[X]) :
    B.eval₂ (cuspEval.comp (j.comp Polynomial.C)) (Q (deltaSeries F)) =
      Q (B.eval₂ PowerSeries.C (deltaSeries F)) := by
  rw [hom_eval₂]
  congr 1
  ext a
  rw [RingHom.comp_apply, RingHom.comp_apply, cuspEval_algebraMap]
  simp [E, Q]

private theorem nat_ne_zero_of_odd {n : ℕ} (h : Odd n) : n ≠ 0 := by
  rw [Nat.odd_iff] at h
  omega

private theorem integral_dilate_delta (m : ℕ) (hm : Odd m) :
    letI : Algebra A L := cuspEval.toAlgebra
    IsIntegral A (Q (dilate m (deltaSeries F))) := by
  classical
  let _ : Algebra A L := cuspEval.toAlgebra
  have hm0 := nat_ne_zero_of_odd hm
  let _ : NeZero m := ⟨hm0⟩
  obtain ⟨M, B, _, hB⟩ := exists_discriminantDilate_relation_modTwo m hm
  let a (i : ℕ) : A := (B i).eval₂ (j.comp Polynomial.C) deltaInLocalization
  let y : L := Q (dilate m (deltaSeries F))
  refine ⟨X ^ M + ∑ i ∈ Finset.range M, monomial i (a i), monic_X_pow_add ?_, ?_⟩
  · refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe M)).mpr ?_)
    intro i hi
    exact (degree_monomial_le i (a i)).trans_lt (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hi))
  · change (X ^ M + ∑ i ∈ Finset.range M, monomial i (a i)).eval₂ cuspEval y = 0
    have ha (i : ℕ) : cuspEval (a i) = Q ((B i).eval₂ PowerSeries.C (deltaSeries F)) := by
      dsimp only [a]
      rw [hom_eval₂, eval_deltaInLocalization, eval₂_cuspEval_C]
    have h := congrArg Q hB
    simpa only [eval₂_add, eval₂_pow, eval₂_X, eval₂_finsetSum, eval₂_monomial, ha, y,
      dilate_eq_expand (d := m) hm0,
      map_add, map_pow, map_sum, map_mul, map_zero] using h

private theorem not_isIntegral_div_of_specialization {K : Type*} [Field K]
    (g : A →+* K) (a b : A) (ha : g a ≠ 0) (hb : g b = 0) (hbn : cuspEval b ≠ 0) :
    letI : Algebra A L := cuspEval.toAlgebra
    ¬ IsIntegral A (cuspEval a / cuspEval b) := by
  let _ : Algebra A L := cuspEval.toAlgebra
  rintro ⟨P, hP, hroot⟩
  change P.eval₂ cuspEval (cuspEval a / cuspEval b) = 0 at hroot
  have h := scaleRoots_eval₂_eq_zero cuspEval (s := b) hroot
  rw [← mul_div_assoc, mul_comm (cuspEval b), mul_div_cancel_right₀ _ hbn,
    eval₂_at_apply] at h
  have hz := cuspEval_injective (h.trans (map_zero cuspEval).symm)
  have he := congrArg g hz
  rw [← eval₂_at_apply, map_zero, ← eval_map,
    map_scaleRoots _ _ _ (by simp [hP.leadingCoeff]),
    hb, scaleRoots_zero, (hP.map g).leadingCoeff] at he
  exact (pow_ne_zero ((P.map g).natDegree) ha) (by simpa using he)

private theorem dilate_admissibility_artin_schreier {d : ℕ} (hd : d ≠ 0) :
    dilate d admissibilitySeries ^ 2 + dilate d admissibilitySeries =
      dilate d (deltaSeries F) + dilate (d * 3) (deltaSeries F) := by
  have hδ : oddSquareTheta = deltaSeries F := oddSquareTheta_eq_X_mul_etaProduct_pow_twentyfour
  have he := congrArg (PowerSeries.expand d hd (R := F)) admissibilitySeries_artin_schreier
  rw [dilate_eq_expand (d := d) hd, dilate_eq_expand (d := d * 3) (by positivity),
    PowerSeries.expand_mul d hd 3 (by decide)]
  simpa only [map_add, map_pow, hδ, dilate_eq_expand (d := d) hd,
    dilate_eq_expand (d := 3) (by decide)] using he

private local instance : CharP (PowerSeries F) 2 :=
  charP_of_injective_ringHom (f := PowerSeries.C)
    (by intro a b h; simpa only [PowerSeries.constantCoeff_C] using
      congrArg PowerSeries.constantCoeff h) 2

private theorem artin_schreier_admissibilitySum (U : Finset ℕ) (hU : ∀ d ∈ U, Odd d) :
    (∑ d ∈ U, dilate d admissibilitySeries) ^ 2 + (∑ d ∈ U, dilate d admissibilitySeries) =
      ∑ d ∈ U, (dilate d (deltaSeries F) + dilate (d * 3) (deltaSeries F)) := by
  rw [← frobenius_def (R := PowerSeries F) 2, map_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun d hd ↦
    dilate_admissibility_artin_schreier (nat_ne_zero_of_odd (hU d hd))

/-- The actual corrected trace cannot agree identically modulo two with the
sum of admissibility dilations. This uses the actual reduced classical Hilbert
polynomial and does not require a normalized trace-to-partition identity. -/
theorem map_cmTraceComparisonSeriesInt_ne_zero {D : ℕ} (hd : 0 < D) (hD : D % 24 = 23)
    (hsq : Squarefree D) :
    PowerSeries.map (Int.castRingHom (ZMod 2)) (cmTraceComparisonSeriesInt hd hD hsq) ≠ 0 := by
  classical
  let _ : Algebra A L := cuspEval.toAlgebra
  let G := edgePolynomial (cmHilbertClassPolynomialModTwo D hD hsq)
  let N := X * G.derivative
  let x : L := E N / E G
  let U : PowerSeries F := ∑ d ∈ D.divisors, dilate d admissibilitySeries
  have hpoly := monic_cmHilbertClassPolynomialModTwo D hD hsq
  have hH0 : (cmHilbertClassPolynomialModTwo D hD hsq).eval 0 ≠ 0 := by
    rw [← coeff_zero_eq_eval_zero]
    exact coeff_zero_cmHilbertClassPolynomialModTwo_ne_zero hd hD hsq
  have hsep : G.Separable :=
    (separable_clearedJPolynomial hpoly (separable_cmHilbertClassPolynomialModTwo hd hD hsq)
      hH0).of_dvd (edgePolynomial_dvd_clearedJPolynomial _)
  let K := AlgebraicClosure ComplexTwoResidue
  let ι := ZMod.castHom (dvd_refl 2) K
  let β : K := cmHorizontalResidue hd hD hsq 1
  have hβ : G.eval₂ ι β = 0 := by
    rw [← eval_map, show G.map ι = _ from edgePolynomial_C_D_factorization hd hD hsq, eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ (1 : ClassGroup (𝓞 (CMField D))))
    simp [β]
  have hβ₀ : β ≠ 0 := (cmHorizontalResidue_pair hd hD hsq 1).1
  have hβ₁ : (eval₂RingHom ι β) s ≠ 0 := by
    change s.eval₂ ι β ≠ 0
    simp only [eval₂_add, eval₂_one, eval₂_X]
    intro h
    have h1 : β = 1 := (CharTwo.add_eq_zero.mp h).symm
    have hG1 := (edgePolynomial_C_D_properties hd hD hsq).2.2.2
    rw [h1, ← map_one ι, eval₂_at_apply, hG1, map_one] at hβ
    exact one_ne_zero hβ
  let g : A →+* K := IsLocalization.Away.lift s (isUnit_iff_ne_zero.mpr hβ₁)
  have hgj (p : F[X]) : g (j p) = p.eval₂ ι β :=
    IsLocalization.Away.lift_eq s _ p
  let a := j (N ^ 2 + N * G)
  let b := j (G ^ 2)
  have hga : g a ≠ 0 := by
    dsimp only [a]
    rw [hgj, eval₂_add, eval₂_pow,
      show (N * G).eval₂ ι β = N.eval₂ ι β * G.eval₂ ι β from eval₂_mul ι β,
      hβ, mul_zero, add_zero]
    exact pow_ne_zero 2 (by
      dsimp only [N]
      rw [eval₂_mul, eval₂_X]
      exact mul_ne_zero hβ₀ (hsep.eval₂_derivative_ne_zero ι hβ))
  have hgb : g b = 0 := by
    dsimp only [b]
    rw [hgj, eval₂_pow, hβ, zero_pow (by decide)]
  have hEG : E G ≠ 0 := by
    simpa only [map_zero] using E_injective.ne (monic_edgePolynomial hpoly).ne_zero
  have hcb : cuspEval b ≠ 0 := by
    dsimp only [b]
    rw [cuspEval_algebraMap, map_pow]
    exact pow_ne_zero 2 hEG
  have hfrac : x ^ 2 + x = cuspEval a / cuspEval b := by
    dsimp only [x, a, b]
    simp only [cuspEval_algebraMap, map_add, map_pow, map_mul]
    field_simp [hEG]
  have hodd : ∀ d ∈ D.divisors, Odd d := by
    intro d hm
    rcases Nat.mem_divisors.mp hm with ⟨⟨c, hc⟩, _⟩
    have hDodd : Odd D := Nat.odd_iff.mpr (by omega)
    rw [hc, Nat.odd_mul] at hDodd
    exact hDodd.1
  have hint : IsIntegral A ((Q U) ^ 2 + Q U) := by
    have h : (Q U) ^ 2 + Q U =
        ∑ d ∈ D.divisors, Q (dilate d (deltaSeries F) + dilate (d * 3) (deltaSeries F)) := by
      rw [← map_pow, ← map_add]
      dsimp only [U]
      rw [artin_schreier_admissibilitySum _ hodd, map_sum]
    rw [h, ← mem_integralClosure_iff]
    apply Subalgebra.sum_mem
    intro d hmem
    rw [map_add]
    apply Subalgebra.add_mem
    · exact integral_dilate_delta d (hodd d hmem)
    · exact integral_dilate_delta (d * 3) ((hodd d hmem).mul (by decide))
  intro hz
  have htrace := map_cmTraceSeriesInt_sub_classNumber_eq_edgeLogDerivative hd hD hsq
  change Q (PowerSeries.map (Int.castRingHom F)
    (cmTraceSeriesInt hd hD hsq - PowerSeries.C (cmClassNumber D : ℤ))) = x at htrace
  have hcompare : PowerSeries.map (Int.castRingHom F)
      (cmTraceSeriesInt hd hD hsq - PowerSeries.C (cmClassNumber D : ℤ)) + U = 0 := by
    rw [← hz, cmTraceComparisonSeriesInt]
    simp only [map_add, map_sub, map_mul, map_traceConstantEisensteinSeries_modTwo, mul_one,
      map_admissibilityEisensteinSeriesAt_modTwo, U]
    abel
  have hxh : x = Q U := by
    have he := CharTwo.add_eq_zero.mp hcompare
    rw [← htrace, he]
  apply not_isIntegral_div_of_specialization g a b hga hgb hcb
  rwa [← hfrac, hxh]

/-- Nonzero-coefficient bound for the actual corrected trace. -/
theorem exists_cmTraceComparisonSeries_nonzero_coeff_bounded {D : ℕ} (hd : 0 < D)
    (hD : D % 24 = 23) (hsq : Squarefree D) :
    ∃ n ≤ (12 * cmClassNumber D + 2) * ∏ p ∈ D.primeFactors, (p + 1),
      (PowerSeries.map (Int.castRingHom (ZMod 2))
        (cmTraceComparisonSeriesInt hd hD hsq)).coeff n ≠ 0 :=
  exists_cmTraceComparisonSeries_coeff_ne_zero_le hd hD hsq
    (map_cmTraceComparisonSeriesInt_ne_zero hd hD hsq)

end

end NewmanParity
