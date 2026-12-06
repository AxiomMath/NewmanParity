module

public import NewmanParity.LevelSixWeightFourLocalPrincipal
import all NewmanParity.LevelSixAnalyticDescent
import all NewmanParity.LevelSixDiagonalFormTrace
import all NewmanParity.LevelSixWeightFourRational
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Partial fractions of the level-six determinant quotient

The open Hauptmodul map transfers the principal coefficients, including at
ramification, to punctured neighborhoods in the complex coordinate. The
remainder after subtracting the principal fractions is entire and vanishes
at infinity.
-/

public section

open Complex Filter Function.Periodic Matrix Polynomial Set Topology UpperHalfPlane
open scoped MatrixGroups

namespace NewmanParity

private theorem eventually_notMem_finset_punctured (S : Finset ℂ) (c : ℂ) :
    ∀ᶠ x in 𝓝[≠] c, x ∉ S := by
  classical
  have h : ((S.erase c : Finset ℂ) : Set ℂ)ᶜ ∈ 𝓝 c :=
    (S.erase c).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
  have hc : ∀ᶠ x in 𝓝[≠] c, x ∈ ({c} : Set ℂ)ᶜ :=
    self_mem_nhdsWithin
  filter_upwards [Filter.Eventually.filter_mono nhdsWithin_le_nhds h, hc] with x hx hxc
  intro hxS
  exact hx (Finset.mem_erase.mpr ⟨hxc, hxS⟩)

private theorem tendsto_levelSixPrincipalFraction {n : ℕ} (hn : 0 < n)
    {P Q : Polynomial ℂ} (hP : P ≠ 0)
    (hQ : ∀ z : ℍ, P.eval (levelSixAnalyticJ z) ≠ 0 →
      levelSixDeterminantWeightFourQuotient hn z =
        Q.eval (levelSixAnalyticJ z) / P.eval (levelSixAnalyticJ z)) (z : ℍ) :
    Tendsto (fun x ↦ (x - levelSixAnalyticJ z) * (Q.eval x / P.eval x))
      (𝓝[≠] (levelSixAnalyticJ z)) (𝓝 (levelSixDeterminantWeightFourPrincipalCoeff hn z)) := by
  let J := levelSixAnalyticJ
  let S := J ⁻¹' ({J z} : Set ℂ)ᶜ
  let l := 𝓝[S] z
  have hmap : map J l = 𝓝[≠] (J z) := by
    rw [show l = 𝓝 z ⊓ 𝓟 (J ⁻¹' ({J z} : Set ℂ)ᶜ) from rfl,
      map_inf_principal_preimage,
      openQuotientMap_levelSixAnalyticJ.isOpenMap.map_nhds_eq
        openQuotientMap_levelSixAnalyticJ.continuous.continuousAt]
    rfl
  have hJ : Tendsto J l (𝓝[≠] (J z)) := le_of_eq hmap
  have hcoe : Tendsto ((↑) : ℍ → ℂ) l (𝓝[≠] (z : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨continuous_coe.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds, ?_⟩
    have hs : ∀ᶠ w in l, w ∈ S := self_mem_nhdsWithin
    filter_upwards [hs] with w hw
    change (w : ℂ) ≠ (z : ℂ)
    intro h
    exact hw (congrArg J (UpperHalfPlane.ext h))
  obtain ⟨A, hA, hAz, hAe⟩ := exists_analyticAt_levelSixDeterminantWeightFourPrincipalCoeff hn z
  have hA' : Tendsto (A ∘ ((↑) : ℍ → ℂ)) l
      (𝓝 (levelSixDeterminantWeightFourPrincipalCoeff hn z)) :=
    hAz ▸ (hA.continuousAt.tendsto.comp (hcoe.mono_right nhdsWithin_le_nhds))
  rw [← hmap, tendsto_map'_iff]
  apply hA'.congr'
  filter_upwards [hAe.comp_tendsto hcoe,
      hJ.eventually (eventually_notMem_finset_punctured P.roots.toFinset (J z))]
    with w hw hreg
  have hzero : P.eval (J w) ≠ 0 := by
    intro hz
    exact hreg (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr hz))
  change A (w : ℂ) = (J w - J z) * (Q.eval (J w) / P.eval (J w))
  rw [← hQ w hzero]
  simpa only [Function.comp_apply, ofComplex_apply] using hw.symm

private theorem differentiableAt_partialFractions (S : Finset ℂ) (a : ℂ → ℂ)
    {x : ℂ} (hx : x ∉ S) : DifferentiableAt ℂ (fun y ↦ ∑ b ∈ S, a b / (y - b)) x := by
  apply DifferentiableAt.fun_sum
  intro b hb
  exact (differentiableAt_const (c := a b)).div (differentiableAt_id.sub_const b)
    (sub_ne_zero.mpr fun h ↦ hx (h.symm ▸ hb))

private theorem exists_entire_sub_partialFractions (S : Finset ℂ) (a g : ℂ → ℂ)
    (hd : ∀ x ∉ S, DifferentiableAt ℂ g x)
    (hl : ∀ c ∈ S, Tendsto (fun x ↦ (x - c) * g x) (𝓝[≠] c) (𝓝 (a c))) :
    ∃ R : ℂ → ℂ, Differentiable ℂ R ∧ ∀ x ∉ S, R x = g x - ∑ b ∈ S, a b / (x - b) := by
  classical
  let r (x : ℂ) := g x - ∑ b ∈ S, a b / (x - b)
  let R (x : ℂ) := if x ∈ S then limUnder (𝓝[≠] x) r else r x
  have hR (x : ℂ) (hx : x ∉ S) : R x = r x := ite_eq_right hx
  have hdiff (x : ℂ) (hx : x ∉ S) : DifferentiableAt ℂ r x :=
    (hd x hx).sub (differentiableAt_partialFractions S a hx)
  have hDR (x : ℂ) (hx : x ∉ S) : DifferentiableAt ℂ R x := by
    apply (hdiff x hx).congr_of_eventuallyEq
    filter_upwards [S.finite_toSet.isClosed.isOpen_compl.mem_nhds hx] with y hy
    exact hR y hy
  refine ⟨R, fun c ↦ ?_, hR⟩
  by_cases hc : c ∈ S
  · let H := Function.update (fun x ↦ (x - c) * r x) c 0
    let M (x : ℂ) := ∑ b ∈ S.erase c, a b / (x - b)
    have hM : DifferentiableAt ℂ M c := differentiableAt_partialFractions _ a (by simp)
    have hlim : Tendsto (fun x ↦ (x - c) * r x) (𝓝[≠] c) (𝓝 0) := by
      have hdiffc : Tendsto (fun x : ℂ ↦ x - c) (𝓝[≠] c) (𝓝 0) := by
        simpa using ((continuous_id.continuousAt (x := c)).tendsto.sub_const c).mono_left
          (show 𝓝[≠] c ≤ 𝓝 c from nhdsWithin_le_nhds)
      have h := (hl c hc).sub ((hdiffc.mul (hM.continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds)).add (tendsto_const_nhds (x := a c)))
      simp only [zero_mul, zero_add, sub_self] at h
      apply h.congr'
      filter_upwards [(self_mem_nhdsWithin : ({c} : Set ℂ)ᶜ ∈ 𝓝[≠] c)] with x hx
      change x ≠ c at hx
      change (x - c) * g x - ((x - c) * M x + a c) = (x - c) * (g x - ∑ b ∈ S, a b / (x - b))
      have hsum : (∑ b ∈ S, a b / (x - b)) = M x + a c / (x - c) :=
        (Finset.sum_erase_add S _ hc).symm
      have hcancel : (x - c) * (a c / (x - c)) = a c := by
        rw [mul_comm, div_mul_cancel₀ _ (sub_ne_zero.mpr hx)]
      rw [hsum, mul_sub, mul_add, hcancel]
    have hHc : ContinuousAt H c := continuousAt_update_same.mpr hlim
    have hHd : ∀ᶠ x in 𝓝[≠] c, DifferentiableAt ℂ H x := by
      filter_upwards [eventually_notMem_finset_punctured S c] with x hx
      have hxc : x ≠ c := fun h ↦ hx (h.symm ▸ hc)
      apply ((differentiableAt_id.sub_const c).mul (hdiff x hx)).congr_of_eventuallyEq
      filter_upwards [continuous_id.continuousAt.eventually_ne hxc] with y hy
      exact Function.update_of_ne hy ..
    have hHa := analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hHd hHc
    have hH := hHa.differentiableAt
    have hrlim : Tendsto r (𝓝[≠] c) (𝓝 (deriv H c)) := by
      apply hH.hasDerivAt.tendsto_slope.congr'
      filter_upwards [(self_mem_nhdsWithin : ({c} : Set ℂ)ᶜ ∈ 𝓝[≠] c)] with x hx
      change x ≠ c at hx
      have hHx : H x = (x - c) * r x := Function.update_of_ne hx ..
      rw [slope_def_field, show H c = 0 by simp [H], hHx, sub_zero, mul_comm,
        mul_div_cancel_right₀ _ (sub_ne_zero.mpr hx)]
    have hRc : R c = deriv H c := (ite_eq_left hc).trans hrlim.limUnder_eq
    apply (analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_).differentiableAt
    · exact (eventually_notMem_finset_punctured S c).mono fun x hx ↦ hDR x hx
    · rw [← continuousWithinAt_compl_self, ContinuousWithinAt, hRc]
      exact hrlim.congr' ((eventually_notMem_finset_punctured S c).mono fun x hx ↦ (hR x hx).symm)
  · exact hDR c hc

private theorem tendsto_levelSixFraction_cusp (a c : ℂ) :
    Tendsto (fun z : ℍ ↦ a / (levelSixAnalyticJ z - c)) atImInfty (𝓝 0) := by
  have hq := qParam_tendsto_atImInfty (show (0 : ℝ) < 1 by norm_num)
  have h := (hq.const_mul a).div (tendsto_qParam_mul_levelSixAnalyticJ_sub c) one_ne_zero
  rw [mul_zero, zero_div] at h
  apply h.congr'
  filter_upwards with z
  change a * qParam 1 (z : ℂ) / (qParam 1 (z : ℂ) * (levelSixAnalyticJ z - c)) = _
  rw [mul_comm a, mul_div_mul_left _ _ (qParam_ne_zero _)]

/-- The full determinant quotient is the sum of its actual principal parts.
The sum is indexed by the Hauptmodul values of the moving fixed forms; any
choice of representatives above these values may be used. -/
theorem levelSixDeterminantWeightFourQuotient_eq_partialFractions {n : ℕ} (hn : 0 < n)
    (repr : ℂ → ℍ)
    (hrepr : ∀ x ∈ levelSixDiagonalFormSupport hn, levelSixAnalyticJ (repr x) = x)
    (z : ℍ) (hz : levelSixDeterminantDiagonalProduct hn z ≠ 0) :
    levelSixDeterminantWeightFourQuotient hn z =
      ∑ x ∈ (finite_levelSixDiagonalFormSupport hn).toFinset,
        levelSixDeterminantWeightFourPrincipalCoeff hn (repr x) / (levelSixAnalyticJ z - x) := by
  classical
  let J := levelSixAnalyticJ
  obtain ⟨P, _, hP⟩ := exists_levelSixDeterminantDiagonalPolynomial hn
  have hP₀ := levelSixDeterminantDiagonalProduct_polynomial_ne_zero hn P hP
  obtain ⟨Q, _, _, hQ⟩ := exists_polynomial_levelSixDeterminantWeightFourQuotient hn P hP
  let S := P.roots.toFinset
  let a (x : ℂ) := levelSixDeterminantWeightFourPrincipalCoeff hn (repr x)
  let g (x : ℂ) := Q.eval x / P.eval x
  have hS : (finite_levelSixDiagonalFormSupport hn).toFinset = S := by
    ext x
    simp [S, levelSixDiagonalFormSupport_eq_roots hn P hP]
  rw [hS]
  have hroot (x : ℂ) : x ∈ S ↔ P.eval x = 0 := by
    exact Multiset.mem_toFinset.trans (Polynomial.mem_roots hP₀)
  obtain ⟨R, hRd, hR⟩ := exists_entire_sub_partialFractions S a g
    (fun x hx ↦ (Polynomial.differentiableAt Q).div
      (Polynomial.differentiableAt P) (mt (hroot x).mpr hx))
    (fun c hc ↦ by
      have h := tendsto_levelSixPrincipalFraction hn hP₀ hQ (repr c)
      have hJ : J (repr c) = c := by
        apply hrepr c
        rwa [← Set.Finite.mem_toFinset (finite_levelSixDiagonalFormSupport hn), hS]
      simpa only [J, a, g, hJ] using h)
  have hJ : Tendsto (fun w : ℍ ↦ ‖J w‖) atImInfty atTop := by
    simpa only [J, one_smul] using tendsto_norm_levelSixAnalyticJ_cusp (1 : SL(2, ℤ))
  have hreg : ∀ᶠ w : ℍ in atImInfty, J w ∉ S := by
    obtain ⟨B, hB⟩ := S.finite_toSet.isCompact.exists_bound_of_continuousOn
      (continuous_id : Continuous (id : ℂ → ℂ)).continuousOn
    filter_upwards [hJ.eventually_ge_atTop (B + 1)] with w hw hwS
    have h : ‖J w‖ ≤ B := hB _ hwS
    linarith
  have hlim : Tendsto (R ∘ J) atImInfty (𝓝 0) := by
    have hsum : Tendsto (fun w : ℍ ↦ ∑ c ∈ S, a c / (J w - c)) atImInfty (𝓝 0) := by
      simpa only [Finset.sum_const_zero] using
        tendsto_finsetSum S (fun c _ ↦ tendsto_levelSixFraction_cusp (a c) c)
    have h := (tendsto_levelSixDeterminantWeightFourQuotient hn).sub hsum
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [hreg] with w hw
    change _ = R (J w)
    rw [hR (J w) hw, hQ w (mt (hroot _).mpr hw)]
  have hb : ∀ᶠ w : ℍ in atImInfty, ‖R (J w)‖ ≤ 1 := by
    have h := hlim.norm
    rw [norm_zero] at h
    exact (h.eventually_lt_const (by norm_num)).mono fun _ h₁ ↦ h₁.le
  rw [atImInfty, eventually_comap, eventually_atTop] at hb
  obtain ⟨Y, hY⟩ := hb
  obtain ⟨B, hB⟩ := exists_levelSix_representative_high_of_norm_gt Y
  have ho : Asymptotics.IsBigO (Bornology.cobounded ℂ) R (fun w : ℂ ↦ w ^ (0 : ℕ)) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop (B + 1)] with w hw
    obtain ⟨u, hu⟩ := surjective_levelSixAnalyticJ w
    obtain ⟨γ, hγ⟩ := hB u (by rw [hu]; linarith)
    rw [pow_zero, norm_one, mul_one, ← hu, ← levelSixAnalyticJ_invariant γ.property]
    exact hY (γ.val u).im hγ.le (γ.val u) rfl
  obtain ⟨K, hK, hKe⟩ := hRd.exists_eq_polynomial_eval_of_isBigO_pow ho
  have hconst : R = fun _ ↦ K.coeff 0 := by
    rw [hKe, Polynomial.eq_C_of_natDegree_le_zero hK]
    simp
  have hzero : K.coeff 0 = 0 := by
    apply tendsto_nhds_unique_of_eventuallyEq (tendsto_const_nhds (x := K.coeff 0)) hlim
    filter_upwards with w
    simp [hconst]
  have hPz : P.eval (J z) ≠ 0 := (hP z).symm ▸ hz
  have he := hR (J z) (mt (hroot _).mp hPz)
  rw [hconst, hzero, eq_comm, sub_eq_zero] at he
  exact (hQ z hPz).trans he

end NewmanParity
