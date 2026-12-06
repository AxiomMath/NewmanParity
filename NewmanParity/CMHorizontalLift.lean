import NewmanParity.CMHorizontalRigidity
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree

/-!
# Lifting the two residue equations for a degree-three quotient

The monic source equation splits over the complex algebraic integers.
Reduction of its linear factors lifts each nonzero residue solution to an
actual eta value. The target equation makes the lifted target close to a
class invariant, hence equal to it by ordinary cycle rigidity.
-/

open NumberField Polynomial UpperHalfPlane

namespace NewmanParity

private abbrev S := integralClosure ℤ ℂ

private noncomputable def sourcePolynomial (j : S) : S[X] :=
  (X + C 27) * (X + C 243) ^ 3 - C j * X ^ 3

private theorem sourcePolynomial_monic (j : S) : (sourcePolynomial j).Monic := by
  have h₁ : IsMonicOfDegree (X + C (27 : S)) 1 :=
    ⟨natDegree_X_add_C _, monic_X_add_C _⟩
  have h₂ : IsMonicOfDegree (X + C (243 : S)) 1 :=
    ⟨natDegree_X_add_C _, monic_X_add_C _⟩
  apply ((h₁.mul (h₂.pow 3)).sub ?_).monic
  exact (natDegree_mul_le (p := C j) (q := X ^ 3)).trans_lt (by simp)

private theorem exists_integral_root_lift {K : Type*} [Field K] (ρ : S →+* K)
    (P : S[X]) (hP : P.Monic) (x : K) (hx : P.eval₂ ρ x = 0) :
    ∃ t : S, ρ t = x ∧ aeval (t : ℂ) P = 0 := by
  classical
  let ι : S →+* ℂ := algebraMap S ℂ
  let Q := P.map ι
  have hQ : Q.Monic := hP.map ι
  have hroot (a : ℂ) (ha : a ∈ Q.roots) : aeval a P = 0 := by
    rw [← eval_map_algebraMap]
    exact (mem_roots hQ.ne_zero).mp ha
  let t (a : {a // a ∈ Q.roots}) : S :=
    ⟨a, isIntegral_trans (R := ℤ) (A := S) _ ⟨P, hP, hroot a a.property⟩⟩
  have hfac : P = (Q.roots.attach.map (fun a ↦ X - C (t a))).prod := by
    apply Polynomial.map_injective ι Subtype.val_injective
    rw [Polynomial.map_multiset_prod, Multiset.map_map]
    simp only [Function.comp_apply, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    change Q = (Q.roots.attach.map (fun a : {a // a ∈ Q.roots} ↦ X - C (a : ℂ))).prod
    rw [show (fun a : {a // a ∈ Q.roots} ↦ X - C (a : ℂ)) =
        (fun a : ℂ ↦ X - C a) ∘ Subtype.val by rfl, ← Multiset.map_map,
      Multiset.attach_map_val]
    have he := (IsAlgClosed.splits Q).eq_prod_roots
    simpa only [hQ.leadingCoeff, map_one, one_mul] using he
  rw [hfac, eval₂_multiset_prod, Multiset.map_map, Multiset.prod_eq_zero_iff,
    Multiset.mem_map] at hx
  obtain ⟨a, _, ha⟩ := hx
  exact ⟨t a, (sub_eq_zero.mp (by simpa only [Function.comp_apply, eval₂_sub, eval₂_X,
    eval₂_C] using ha)).symm, hroot a a.property⟩

private theorem cast_odd_of_charTwo {K : Type*} [Field K] [CharP K 2]
    (n : ℕ) (hn : n % 2 = 1) : (n : K) = 1 := by
  nth_rw 1 [show n = 2 * (n / 2) + 1 by omega]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
    CharP.ofNat_eq_zero K 2, zero_mul, zero_add]

private theorem sourcePolynomial_eval₂_charTwo {K : Type*} [Field K] [CharP K 2]
    (ρ : S →+* K) (j : S) (x : K) :
    (sourcePolynomial j).eval₂ ρ x = (x + 1) ^ 4 - ρ j * x ^ 3 := by
  simp only [sourcePolynomial, eval₂_sub, eval₂_mul, eval₂_add, eval₂_X, eval₂_C,
    eval₂_pow, eval₂_ofNat, map_ofNat, show (27 : K) = 1 from cast_odd_of_charTwo 27 (by decide),
    show (243 : K) = 1 from cast_odd_of_charTwo 243 (by decide)]
  rw [pow_succ' _ 3]

/-- Both residue relations lift simultaneously to the actual ordered pair
of CM singular moduli. -/
theorem exists_horizontal_period_of_residue_pair {D : ℕ}
    (hd : 0 < D) (hD : D % 24 = 23) (hsq : Squarefree D)
    (A B : ClassGroup (𝓞 (CMField D))) {x : AlgebraicClosure ComplexTwoResidue}
    (hx : x ≠ 0)
    (hsource : (x + 1) ^ 4 / x ^ 3 = algebraMap _ _ (cmClassJResidue hD hsq A))
    (htarget : (x + 1) ^ 4 / x = algebraMap _ _ (cmClassJResidue hD hsq B)) :
    ∃ (z : ℍ) (ht : IsIntegral ℤ (levelThreeAnalyticT z)),
      modularJ z = cmClassJ D A ∧
      modularJ (scalePoint 3 (by decide) z) = cmClassJ D B ∧
      complexTwoAlgClosedResidueMap ⟨levelThreeAnalyticT z, ht⟩ = x := by
  let ρ := complexTwoAlgClosedResidueMap
  let J : S := ⟨cmClassJ D A, cmClassJ_isIntegral D hD hsq A⟩
  let J' : S := ⟨cmClassJ D B, cmClassJ_isIntegral D hD hsq B⟩
  change (x + 1) ^ 4 / x ^ 3 = ρ J at hsource
  change (x + 1) ^ 4 / x = ρ J' at htarget
  have hroot : (sourcePolynomial J).eval₂ ρ x = 0 := by
    rw [sourcePolynomial_eval₂_charTwo, sub_eq_zero]
    exact (div_eq_iff (pow_ne_zero _ hx)).mp hsource
  obtain ⟨t, ht, htroot⟩ := exists_integral_root_lift ρ (sourcePolynomial J)
    (sourcePolynomial_monic J) x hroot
  have htn : (t : ℂ) ≠ 0 := fun h ↦ hx (ht.symm.trans
    (by rw [show t = 0 from Subtype.ext h, map_zero]))
  obtain ⟨z, hz⟩ := exists_levelThreeAnalyticT_eq (t : ℂ) htn
  have hj : modularJ z = cmClassJ D A := by
    rw [modularJ_eq_levelThreeSourceJ, levelThreeSourceJ, hz,
      div_eq_iff (pow_ne_zero _ htn)]
    simpa only [sourcePolynomial, map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C,
      map_ofNat, sub_eq_zero, show algebraMap S ℂ J = cmClassJ D A from rfl] using htroot
  let b : S := (t + 27) * (t + 3) ^ 3
  have hres : complexTwoResidueMap b = complexTwoResidueMap (J' * t) := by
    apply (algebraMap ComplexTwoResidue (AlgebraicClosure ComplexTwoResidue)).injective
    change ρ b = ρ (J' * t)
    have ha := (div_eq_iff hx).mp htarget
    simp only [b, map_mul, map_add, map_pow, map_ofNat, ht,
      show (27 : AlgebraicClosure ComplexTwoResidue) = 1 from cast_odd_of_charTwo 27 (by decide),
      show (3 : AlgebraicClosure ComplexTwoResidue) = 1 from cast_odd_of_charTwo 3 (by decide)]
    simpa only [pow_succ' (x + 1) 3] using ha
  have hval : complexTwoValuationSubring.valuation (t : ℂ) = 1 := by
    rw [← complexTwoResidueMap_ne_zero_iff]
    intro h
    apply hx
    rw [← ht]
    change algebraMap ComplexTwoResidue _ (complexTwoResidueMap t) = 0
    rw [h, map_zero]
  have hclose := (complexTwoResidueMap_eq_iff_sub_valuation_lt_one b (J' * t)).mp hres
  have he : modularJ (scalePoint 3 (by decide) z) - cmClassJ D B =
      ((b : ℂ) - ((J' * t : S) : ℂ)) / (t : ℂ) := by
    rw [modularJ_scaleThree_eq_levelThreeTargetJ, levelThreeTargetJ, hz]
    change _ = (((t : ℂ) + 27) * ((t : ℂ) + 3) ^ 3 -
      cmClassJ D B * (t : ℂ)) / (t : ℂ)
    field_simp
  have hclose' : complexTwoValuationSubring.valuation
      (modularJ (scalePoint 3 (by decide) z) - cmClassJ D B) < 1 := by
    rw [he, complexTwoValuationSubring.valuation.map_div, hval, div_one]
    exact hclose
  have hzi : IsIntegral ℤ (levelThreeAnalyticT z) := by
    rw [hz]
    exact t.property
  have hr : (⟨levelThreeAnalyticT z, hzi⟩ : S) = t := Subtype.ext hz
  refine ⟨z, hzi, hj, modularJ_scaleThree_eq_cmClassJ_of_close hd hD hsq A B z hj hclose', ?_⟩
  change ρ (⟨levelThreeAnalyticT z, hzi⟩ : S) = x
  rw [hr, ht]

end NewmanParity
