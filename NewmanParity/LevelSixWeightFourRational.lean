module

public import NewmanParity.LevelSixWeightFourCuspGerm
public import NewmanParity.LevelSixDiagonalFormTrace
import all NewmanParity.LevelSixWeightFourQuotient
import all NewmanParity.LevelSixWeightFourDifferential
import all NewmanParity.LevelSixAnalyticDescent
import all NewmanParity.LevelSixDiagonalFormTrace
import all NewmanParity.LevelSixDiagonalOrder
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Rational descent of the actual determinant quotient

Multiplying by the actual diagonal product clears the denominators as a
finite sum of erased products. This numerator is analytic on the whole
upper half-plane, including at the deleted poles of the quotient.
-/

public section

open Complex Filter Matrix Polynomial Set Topology UpperHalfPlane
open scoped BigOperators MatrixGroups Manifold

namespace NewmanParity

private theorem analyticAt_determinantEtaRatio {n : ℕ} (hn : 0 < n)
    (c : LevelSixDeterminantCoset n) (z : ℍ) :
    AnalyticAt ℂ (determinantEtaRatio hn c ∘ ofComplex) (z : ℂ) := by
  let M := Quotient.out c
  let A := M.realMatrix hn
  let E := levelSixWeightFourEta ∘ ofComplex
  let G := realMobiusChart A
  have hA : 0 < A.det.val := realMatrix_det_pos hn M
  have haE (w : ℍ) : AnalyticAt ℂ E (w : ℂ) :=
    (UpperHalfPlane.mdifferentiable_iff.mp mdifferentiable_levelSixWeightFourEta).analyticAt
      (isOpen_upperHalfPlaneSet.mem_nhds w.coe_im_pos)
  have hE₀ : E (z : ℂ) ≠ 0 := by simpa [E] using levelSixWeightFourEta_ne_zero z
  have hG : AnalyticAt ℂ G (z : ℂ) := analyticAt_realMobiusChart A z
  have hEG : AnalyticAt ℂ (E ∘ G) (z : ℂ) :=
    (show AnalyticAt ℂ E (G z) by dsimp only [G]; rw [realMobiusChart_coe hA]; exact haE _).comp hG
  have hden : AnalyticAt ℂ (UpperHalfPlane.denom A) (z : ℂ) :=
    (analyticAt_const.fun_mul analyticAt_id).fun_add analyticAt_const
  have hf : AnalyticAt ℂ (fun w : ℂ ↦
      ((A.det.val : ℂ) ^ 2 / UpperHalfPlane.denom A w ^ 4 * (E ∘ G) w) / E w) (z : ℂ) :=
    by
      apply AnalyticAt.fun_div _ (haE z) hE₀
      exact (analyticAt_const.fun_div (hden.fun_pow 4)
        (pow_ne_zero 4 (denom_ne_zero A z))).fun_mul hEG
  apply hf.congr
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.coe_im_pos] with w hw
  let u : ℍ := ⟨w, hw⟩
  change (fun v : ℂ ↦
    ((A.det.val : ℂ) ^ 2 / UpperHalfPlane.denom A v ^ 4 * (E ∘ G) v) / E v) (u : ℂ) =
      (determinantEtaRatio hn c ∘ ofComplex) (u : ℂ)
  simp only [E, G, Function.comp_apply, realMobiusChart_coe hA u, ofComplex_apply,
    determinantEtaRatio, levelSixDeterminantTransportEta_out, levelSixWeightFourTransport, A, M]

/-- The actual quotient with its diagonal-product denominator cleared. -/
noncomputable def levelSixDeterminantWeightFourNumerator {n : ℕ} (hn : 0 < n) (z : ℍ) : ℂ := by
  classical
  letI := movingFintype hn
  exact ∑ c : LevelSixMovingDeterminantCoset hn,
    ((n : ℂ) * determinantEtaRatio hn c.val z) *
      ∏ d ∈ (Finset.univ : Finset (LevelSixMovingDeterminantCoset hn)).erase c,
        levelSixDeterminantDiagonalFactor hn d.val z

private theorem analyticAt_finset_sum {ι : Type*} (s : Finset ι) {F : ι → ℂ → ℂ} (z : ℂ)
    (hF : ∀ i ∈ s, AnalyticAt ℂ (F i) z) : AnalyticAt ℂ (fun w ↦ ∑ i ∈ s, F i w) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using analyticAt_const (v := (0 : ℂ))
  | @insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using (hF i (Finset.mem_insert_self i s)).fun_add
      (ih (fun j hj ↦ hF j (Finset.mem_insert_of_mem hj)))

private theorem analyticAt_finset_prod' {ι : Type*} (s : Finset ι) {F : ι → ℂ → ℂ} (z : ℂ)
    (hF : ∀ i ∈ s, AnalyticAt ℂ (F i) z) : AnalyticAt ℂ (fun w ↦ ∏ i ∈ s, F i w) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using analyticAt_const (v := (1 : ℂ))
  | @insert i s hi ih =>
    simpa only [Finset.prod_insert hi] using (hF i (Finset.mem_insert_self i s)).fun_mul
      (ih (fun j hj ↦ hF j (Finset.mem_insert_of_mem hj)))

/-- The cleared numerator is analytic even at determinant fixed points. -/
theorem analyticAt_levelSixDeterminantWeightFourNumerator {n : ℕ} (hn : 0 < n) (z : ℍ) :
    AnalyticAt ℂ (levelSixDeterminantWeightFourNumerator hn ∘ ofComplex) (z : ℂ) := by
  classical
  let C := LevelSixMovingDeterminantCoset hn
  let : Fintype C := movingFintype hn
  change AnalyticAt ℂ (fun w : ℂ ↦ ∑ c : C,
    ((n : ℂ) * determinantEtaRatio hn c.val (ofComplex w)) *
      ∏ d ∈ (Finset.univ : Finset C).erase c,
        levelSixDeterminantDiagonalFactor hn d.val (ofComplex w)) (z : ℂ)
  apply analyticAt_finset_sum
  intro c _
  apply (analyticAt_const.fun_mul (analyticAt_determinantEtaRatio hn c.val z)).fun_mul
  exact analyticAt_finset_prod' _ _
    (fun d _ ↦ analyticAt_levelSixDeterminantDiagonalFactor hn d.val z)

/-- Off the zeros of the reduced product, the genuine denominator is cleared. -/
theorem levelSixDeterminantWeightFourNumerator_eq_mul {n : ℕ} (hn : 0 < n) (z : ℍ)
    (hz : levelSixDeterminantDiagonalProduct hn z ≠ 0) :
    levelSixDeterminantWeightFourNumerator hn z = levelSixDeterminantDiagonalProduct hn z *
      levelSixDeterminantWeightFourQuotient hn z := by
  classical
  let C := LevelSixMovingDeterminantCoset hn
  let : Fintype C := movingFintype hn
  let f (c : C) := levelSixDeterminantDiagonalFactor hn c.val z
  change (∏ c : C, f c) ≠ 0 at hz
  change (∑ c : C, ((n : ℂ) * determinantEtaRatio hn c.val z) *
      ∏ d ∈ Finset.univ.erase c, f d) =
    (∏ c : C, f c) * ∑ c : C, (n : ℂ) * determinantEtaRatio hn c.val z / f c
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c hc
  have hc₀ : f c ≠ 0 := by
    intro h
    exact hz (Finset.prod_eq_zero hc h)
  rw [← Finset.prod_erase_mul _ _ hc]
  field_simp [hc₀]

private theorem continuous_levelSixDeterminantWeightFourNumerator {n : ℕ} (hn : 0 < n) :
    Continuous (levelSixDeterminantWeightFourNumerator hn) := by
  apply (UpperHalfPlane.mdifferentiable_iff.mpr ?_).continuous
  intro w hw
  have h := (analyticAt_levelSixDeterminantWeightFourNumerator hn (ofComplex w)).differentiableAt
  simpa only [ofComplex_apply_of_im_pos hw] using h.differentiableWithinAt

private theorem levelSixDeterminantDiagonalProduct_polynomial_ne_zero {n : ℕ}
    (hn : 0 < n) (P : Polynomial ℂ)
    (hP : ∀ z : ℍ, P.eval (levelSixAnalyticJ z) = levelSixDeterminantDiagonalProduct hn z) :
    P ≠ 0 := by
  intro h
  apply analyticOrderAt_levelSixDeterminantDiagonalProduct_ne_top hn UpperHalfPlane.I
  apply analyticOrderAt_eq_top.mpr
  filter_upwards with w
  simpa [h] using (hP (ofComplex w)).symm

private theorem levelSixDeterminantWeightFourNumerator_invariant {n : ℕ} (hn : 0 < n)
    (g : levelSixProjectiveGroup) (z : ℍ) :
    levelSixDeterminantWeightFourNumerator hn (g.val z) =
      levelSixDeterminantWeightFourNumerator hn z := by
  obtain ⟨P, _, hP⟩ := exists_levelSixDeterminantDiagonalPolynomial hn
  have hPn := levelSixDeterminantDiagonalProduct_polynomial_ne_zero hn P hP
  let S : Set ℂ := {x | P.eval x = 0}
  have hs : S.Finite := by
    refine (P.roots.toFinset.finite_toSet).subset (fun x hx ↦ ?_)
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hPn).mpr hx)
  have hd : Dense (levelSixAnalyticJ ⁻¹' Sᶜ) :=
    openQuotientMap_levelSixAnalyticJ.dense_preimage_iff.mpr (hs.countable.dense_compl ℂ)
  let F := levelSixDeterminantWeightFourNumerator hn
  have hF : Continuous F := continuous_levelSixDeterminantWeightFourNumerator hn
  have hg : Continuous g.val := by
    change Continuous (g • ·)
    exact continuous_const_smul g
  have he : F ∘ g.val = F := Continuous.ext_on hd (hF.comp hg) hF (fun w hw ↦ by
    have h₀ : levelSixDeterminantDiagonalProduct hn w ≠ 0 := by
      rw [← hP]
      exact hw
    have h₁ : levelSixDeterminantDiagonalProduct hn (g.val w) ≠ 0 := by
      rwa [levelSixDeterminantDiagonalProduct_invariant hn g]
    change levelSixDeterminantWeightFourNumerator hn (g.val w) =
      levelSixDeterminantWeightFourNumerator hn w
    rw [levelSixDeterminantWeightFourNumerator_eq_mul hn _ h₁,
      levelSixDeterminantWeightFourNumerator_eq_mul hn _ h₀,
      levelSixDeterminantDiagonalProduct_invariant hn g,
      levelSixDeterminantWeightFourQuotient_invariant hn g])
  exact congrFun he z

private theorem norm_eval_le_coeffSum (P : Polynomial ℂ) (x : ℂ) (hx : 1 ≤ ‖x‖) :
    ‖P.eval x‖ ≤ (∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i‖) * ‖x‖ ^ P.natDegree := by
  rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  rw [norm_mul, norm_pow]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact pow_le_pow_right₀ hx (Nat.le_of_lt_succ (Finset.mem_range.mp hi))

/-- The invariant quotient has its actual diagonal polynomial as denominator.
Equality is asserted off the zeros; totalized values at poles are not used. -/
theorem exists_polynomial_levelSixDeterminantWeightFourQuotient {n : ℕ} (hn : 0 < n)
    (P : Polynomial ℂ)
    (hP : ∀ z : ℍ, P.eval (levelSixAnalyticJ z) = levelSixDeterminantDiagonalProduct hn z) :
    ∃ Q : Polynomial ℂ, Q.natDegree ≤ P.natDegree ∧
      (∀ z : ℍ, Q.eval (levelSixAnalyticJ z) = levelSixDeterminantWeightFourNumerator hn z) ∧
      ∀ z : ℍ, P.eval (levelSixAnalyticJ z) ≠ 0 →
        levelSixDeterminantWeightFourQuotient hn z = Q.eval (levelSixAnalyticJ z) /
          P.eval (levelSixAnalyticJ z) := by
  let F := levelSixDeterminantWeightFourNumerator hn
  let G := levelSixDeterminantWeightFourQuotient hn
  let J := levelSixAnalyticJ
  let C := ∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i‖
  have hPn := levelSixDeterminantDiagonalProduct_polynomial_ne_zero hn P hP
  have hD : ∀ᶠ z : ℍ in atImInfty, P.eval (J z) ≠ 0 := by
    let S : Set ℂ := {x | P.eval x = 0}
    have hs : S.Finite := (P.roots.toFinset.finite_toSet).subset (fun x hx ↦ by
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hPn).mpr hx))
    obtain ⟨R, hR⟩ := hs.isCompact.exists_bound_of_continuousOn
      (continuous_id : Continuous (id : ℂ → ℂ)).continuousOn
    have hJ := tendsto_norm_levelSixAnalyticJ_cusp (1 : SL(2, ℤ))
    simp only [one_smul] at hJ
    filter_upwards [(tendsto_atTop.1 hJ (R + 1))] with z hz hzero
    have hr : ‖J z‖ ≤ R := hR _ hzero
    linarith
  have hG : ∀ᶠ z : ℍ in atImInfty, ‖G z‖ ≤ 1 := by
    have h := (tendsto_levelSixDeterminantWeightFourQuotient hn).norm
    rw [norm_zero] at h
    exact (h.eventually_lt_const (by norm_num)).mono fun _ hz ↦ hz.le
  have hbound : ∀ᶠ z : ℍ in atImInfty,
      1 ≤ ‖J z‖ → ‖F z‖ ≤ C * ‖J z‖ ^ P.natDegree := by
    filter_upwards [hD, hG] with z hz hg hJ
    rw [show F z = P.eval (J z) * G z from by
      exact (levelSixDeterminantWeightFourNumerator_eq_mul hn z ((hP z) ▸ hz)).trans
        (congrArg (· * G z) (hP z).symm), norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hg).trans (norm_eval_le_coeffSum P _ hJ)
  rw [atImInfty, eventually_comap, eventually_atTop] at hbound
  obtain ⟨Y, hY⟩ := hbound
  obtain ⟨R, hR⟩ := exists_levelSix_representative_high_of_norm_gt Y
  obtain ⟨Q, hQ, hQeval⟩ := exists_polynomial_levelSixAnalyticJ (F := F) (N := P.natDegree)
    (C := C) (R := max 1 (R + 1)) (analyticAt_levelSixDeterminantWeightFourNumerator hn)
    (levelSixDeterminantWeightFourNumerator_invariant hn) (by
      intro z hz
      obtain ⟨g, hg⟩ := hR z (by linarith [(le_max_right 1 (R + 1)).trans hz])
      have hJ : 1 ≤ ‖J (g.val z)‖ := by
        dsimp only [J]
        rw [levelSixAnalyticJ_invariant g.property]
        exact (le_max_left 1 _).trans hz
      have h := hY (g.val z).im hg.le (g.val z) rfl hJ
      simpa only [F, J, levelSixDeterminantWeightFourNumerator_invariant hn g,
        levelSixAnalyticJ_invariant g.property] using h)
  refine ⟨Q, hQ, hQeval, fun z hz ↦ (eq_div_iff hz).mpr ?_⟩
  rw [hQeval]
  dsimp only [F]
  rw [levelSixDeterminantWeightFourNumerator_eq_mul hn _ ((hP z) ▸ hz), ← hP, mul_comm]

end NewmanParity
