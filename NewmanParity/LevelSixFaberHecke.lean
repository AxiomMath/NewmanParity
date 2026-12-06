module

public import NewmanParity.LevelSixDeterminantHecke
public import NewmanParity.LevelSixAnalyticFaber
import NewmanParity.LevelSixAnalyticDescent
import NewmanParity.LevelSixCuspRepresentatives
import all NewmanParity.LevelSixOrbitMap
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Good-prime Hecke action on the actual level-six Faber functions

The cusp terms are `q⁻ᵐᵖ` and, only when `p | m`, `p q⁻ᵐ⁄ᵖ`.
The translated polar terms cancel by the finite geometric sum of
primitive roots of unity. Every positive-order remainder tends to zero,
so holomorphic descent through the Hauptmodul gives equality on `ℍ`.
-/

public section

open Complex Filter Function Function.Periodic UpperHalfPlane
open scoped BigOperators Topology

namespace NewmanParity

private theorem tendsto_affine_atImInfty (a b d : ℝ) (ha : 0 < a) (hd : 0 < d) :
    Tendsto (fun z : ℍ ↦ ofComplex (((a : ℂ) * (z : ℂ) + (b : ℂ)) / (d : ℂ)))
      atImInfty atImInfty := by
  have him (z : ℍ) : im (((a : ℂ) * (z : ℂ) + (b : ℂ)) / (d : ℂ)) = (a / d) * z.im := by
    simp only [div_ofReal_im, add_im, ofReal_im, add_zero, mul_im, zero_mul, ofReal_re]
    change a * z.im * d⁻¹ = _
    ring
  rw [atImInfty, tendsto_comap_iff]
  have hpt (z : ℍ) : (ofComplex (((a : ℂ) * (z : ℂ) + (b : ℂ)) / (d : ℂ))).im =
      (a / d) * z.im := by
    rw [ofComplex_apply_of_im_pos (him z ▸ mul_pos (div_pos ha hd) z.im_pos)]
    exact him z
  simpa only [Function.comp_def, hpt] using
    (tendsto_comap.const_mul_atTop (div_pos ha hd) :
      Tendsto (fun z : ℍ ↦ (a / d) * z.im) (comap UpperHalfPlane.im atTop) atTop)

private theorem qParam_primeUp {p : ℕ} (hp : 0 < p) (z : ℍ) :
    qParam 1 ((ofComplex ((p : ℂ) * (z : ℂ)) : ℍ) : ℂ) = qParam 1 (z : ℂ) ^ p := by
  have him : 0 < im ((p : ℂ) * (z : ℂ)) := by
    simpa only [← ofReal_natCast, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero,
      UpperHalfPlane.coe_im] using
      mul_pos (show (0 : ℝ) < p by exact_mod_cast hp) z.im_pos
  rw [ofComplex_apply_of_im_pos him, qParam, qParam, ← Complex.exp_natCast_mul]
  congr 1
  ring

private noncomputable def primePhase (p : ℕ) : ℂ := Complex.exp (2 * Real.pi * I / p)

private theorem qParam_primeDown {p : ℕ} (hp : 0 < p) (j : ℕ) (z : ℍ) :
    qParam 1 ((ofComplex (((z : ℂ) + (j : ℂ)) / (p : ℂ)) : ℍ) : ℂ) =
      primePhase p ^ j * qParam (p : ℝ) (z : ℂ) := by
  have him : 0 < im (((z : ℂ) + (j : ℂ)) / (p : ℂ)) := by
    simpa only [← ofReal_natCast, div_ofReal_im, add_im, ofReal_im, add_zero,
      UpperHalfPlane.coe_im] using
      div_pos z.im_pos (show (0 : ℝ) < p by exact_mod_cast hp)
  rw [ofComplex_apply_of_im_pos him, primePhase, qParam, qParam, ← Complex.exp_natCast_mul,
    ← Complex.exp_add]
  simp only [ofReal_one, div_one, ofReal_natCast]
  congr 1
  ring

private theorem qParam_width_pow (p : ℕ) (hp : 0 < p) (z : ℍ) :
    qParam (p : ℝ) (z : ℂ) ^ p = qParam 1 (z : ℂ) := by
  rw [qParam, qParam, ← Complex.exp_natCast_mul, ofReal_natCast, ofReal_one, div_one]
  congr 1
  field_simp [show (p : ℂ) ≠ 0 by exact_mod_cast hp.ne']

private theorem sum_primePhase_inv_pow {p : ℕ} (hp : 0 < p) [NeZero p] (m : ℕ) :
    ∑ j : ZMod p, ((primePhase p ^ j.val)⁻¹) ^ m = if p ∣ m then (p : ℂ) else 0 := by
  let e := (ZMod.finEquiv p).toEquiv
  have he (j : Fin p) : (e j).val = j.val := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    rfl
  rw [← Fintype.sum_equiv e (fun j : Fin p ↦ ((primePhase p ^ j.val)⁻¹) ^ m)
    (fun j : ZMod p ↦ ((primePhase p ^ j.val)⁻¹) ^ m) (fun j ↦ by rw [he])]
  simp_rw [← inv_pow, ← pow_mul, Nat.mul_comm _ m, pow_mul]
  rw [Fin.sum_univ_eq_sum_range]
  have hr : IsPrimitiveRoot (primePhase p) p := Complex.isPrimitiveRoot_exp p hp.ne'
  have heq : ((primePhase p)⁻¹) ^ m = 1 ↔ p ∣ m := by
    rw [inv_pow, inv_eq_one, hr.pow_eq_one_iff_dvd]
  by_cases hm : p ∣ m
  · simp only [ite_eq_left hm, heq.mpr hm, one_pow, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one]
  · have he' : ((primePhase p)⁻¹ ^ m) ^ p = 1 := by
      rw [← pow_mul, inv_pow, Nat.mul_comm m p, pow_mul, hr.pow_eq_one, one_pow, inv_one]
    rw [ite_eq_right hm, geom_sum_eq (mt heq.mp hm), he', sub_self, zero_div]

private theorem sum_primeDown_poles {p : ℕ} (hp : 0 < p) [NeZero p] (m : ℕ) (z : ℍ) :
    ∑ j : ZMod p, (qParam 1 ((ofComplex (((z : ℂ) + (j.val : ℂ)) / (p : ℂ)) : ℍ) : ℂ))⁻¹ ^ m =
      if p ∣ m then (p : ℂ) * (qParam 1 (z : ℂ))⁻¹ ^ (m / p) else 0 := by
  simp only [qParam_primeDown hp, mul_inv_rev, mul_pow, ← Finset.mul_sum, sum_primePhase_inv_pow hp]
  by_cases hm : p ∣ m
  · have hqp : ((qParam (p : ℝ) (z : ℂ))⁻¹) ^ m = (qParam 1 (z : ℂ))⁻¹ ^ (m / p) := by
      calc
        _ = (((qParam (p : ℝ) (z : ℂ))⁻¹) ^ p) ^ (m / p) := by
          rw [← pow_mul, Nat.mul_comm p, Nat.div_mul_cancel hm]
        _ = _ := by rw [inv_pow, qParam_width_pow p hp]
    simp only [ite_eq_left hm, hqp, mul_comm]
  · simp only [ite_eq_right hm, mul_zero]

private theorem eq_zero_of_invariant_tendsto_cusp {F : ℍ → ℂ}
    (ha : ∀ z : ℍ, AnalyticAt ℂ (F ∘ ofComplex) (z : ℂ))
    (hi : ∀ (g : levelSixProjectiveGroup) (z : ℍ), F (g.val z) = F z)
    (ht : Tendsto F atImInfty (𝓝 0)) (z : ℍ) : F z = 0 := by
  have hb : ∀ᶠ u : ℍ in atImInfty, ‖F u‖ ≤ 1 := by
    have h := ht.norm
    rw [norm_zero] at h
    exact (h.eventually_lt_const (by norm_num)).mono fun _ hu ↦ hu.le
  rw [atImInfty, eventually_comap, eventually_atTop] at hb
  obtain ⟨Y, hY⟩ := hb
  obtain ⟨R, hR⟩ := exists_levelSix_representative_high_of_norm_gt Y
  obtain ⟨P, hP, he⟩ := exists_polynomial_levelSixAnalyticJ (N := 0) (C := 1) (R := R + 1)
    ha hi (by
      intro u hu
      obtain ⟨g, hg⟩ := hR u (by linarith)
      rw [pow_zero, mul_one, ← hi g u]
      exact hY (g.val u).im hg.le (g.val u) rfl)
  have hk (u : ℍ) : F u = P.coeff 0 := by
    calc
      F u = P.eval (levelSixAnalyticJ u) := (he u).symm
      _ = P.coeff 0 := by nth_rw 1 [Polynomial.eq_C_of_natDegree_le_zero hP]; simp
  have hz : P.coeff 0 = 0 := by
    apply tendsto_nhds_unique_of_eventuallyEq (tendsto_const_nhds (x := P.coeff 0)) ht
    exact Filter.Eventually.of_forall (fun u ↦ (hk u).symm)
  exact (hk z).trans hz

private theorem tendsto_levelSixFaberHecke_sub_poles {p m : ℕ} (hp : p.Prime)
    (hc : p.Coprime 6) :
    Tendsto (fun z : ℍ ↦ levelSixDeterminantHecke hp.pos (levelSixFaber ℂ m).eval z -
      ((qParam 1 (z : ℂ))⁻¹ ^ (m * p) +
        if p ∣ m then (p : ℂ) * (qParam 1 (z : ℂ))⁻¹ ^ (m / p) else 0)) atImInfty (𝓝 0) := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let r (z : ℍ) := (levelSixFaber ℂ m).eval (levelSixAnalyticJ z) - (qParam 1 (z : ℂ))⁻¹ ^ m
  let U (z : ℍ) := ofComplex ((p : ℂ) * (z : ℂ))
  let V (b : ZMod p) (z : ℍ) := ofComplex (((z : ℂ) + (b.val : ℂ)) / (p : ℂ))
  have hpℝ : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hu : Tendsto U atImInfty atImInfty := by
    simpa only [U, ofReal_natCast, ofReal_zero, add_zero, ofReal_one, div_one] using
      tendsto_affine_atImInfty p 0 1 hpℝ one_pos
  have hv (b : ZMod p) : Tendsto (V b) atImInfty atImInfty := by
    simpa only [V, ofReal_one, one_mul, ofReal_natCast] using
      tendsto_affine_atImInfty 1 b.val p one_pos hpℝ
  have hr : Tendsto r atImInfty (𝓝 0) := tendsto_levelSixAnalyticFaber_sub_pole m
  have hs : Tendsto (fun z : ℍ ↦ ∑ b : ZMod p, r (V b z)) atImInfty (𝓝 0) := by
    simpa only [Finset.sum_const_zero, Function.comp_apply] using
      tendsto_finsetSum (Finset.univ : Finset (ZMod p)) (fun b _ ↦ hr.comp (hv b))
  have h := (hr.comp hu).add hs
  rw [add_zero] at h
  apply h.congr'
  filter_upwards with z
  change r (U z) + (∑ b : ZMod p, r (V b z)) = _
  rw [levelSixDeterminantHecke_prime hp hc]
  have hU : (qParam 1 (U z : ℂ))⁻¹ ^ m = (qParam 1 (z : ℂ))⁻¹ ^ (m * p) := by
    dsimp only [U]
    rw [qParam_primeUp hp.pos, ← inv_pow, ← pow_mul, Nat.mul_comm p m]
  simp only [r, Finset.sum_sub_distrib, hU, V, sum_primeDown_poles hp.pos, U]
  ring

/-- At a good prime this is the full weight-zero Hecke relation, not only
an equality of formal Laurent polynomials. It retains the factor `p` in
the second term, and has no correction depending on the discriminant. -/
theorem levelSixDeterminantHecke_levelSixFaber {p m : ℕ} (hp : p.Prime)
    (hc : p.Coprime 6) (z : ℍ) :
    levelSixDeterminantHecke hp.pos (levelSixFaber ℂ m).eval z =
      (levelSixFaber ℂ (m * p)).eval (levelSixAnalyticJ z) +
        if p ∣ m then (p : ℂ) * (levelSixFaber ℂ (m / p)).eval (levelSixAnalyticJ z) else 0 := by
  let T (w : ℍ) := levelSixDeterminantHecke hp.pos (levelSixFaber ℂ m).eval w
  let S (w : ℍ) := (levelSixFaber ℂ (m * p)).eval (levelSixAnalyticJ w) +
    if p ∣ m then (p : ℂ) * (levelSixFaber ℂ (m / p)).eval (levelSixAnalyticJ w) else 0
  apply sub_eq_zero.mp
  change (fun w : ℍ ↦ T w - S w) z = 0
  refine eq_zero_of_invariant_tendsto_cusp (F := fun w : ℍ ↦ T w - S w) ?_ ?_ ?_ z
  · intro w
    have hT := analyticAt_levelSixDeterminantHecke hp.pos (levelSixFaber ℂ m).eval
      (fun x ↦ AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) (levelSixFaber ℂ m) x trivial) w
    have hF (k : ℕ) : AnalyticAt ℂ (fun u : ℂ ↦
        (levelSixFaber ℂ k).eval (levelSixAnalyticJ (ofComplex u))) (w : ℂ) :=
      analyticOnNhd_levelSixTraceArgument (levelSixFaber ℂ k) (w : ℂ) w.coe_im_pos
    change AnalyticAt ℂ (fun v : ℂ ↦ T (ofComplex v) - S (ofComplex v)) (w : ℂ)
    unfold S
    split_ifs with h
    · exact hT.fun_sub ((hF _).fun_add (analyticAt_const.fun_mul (hF _)))
    · exact hT.fun_sub ((hF _).fun_add analyticAt_const)
  · intro g w
    simp only [T, S, levelSixDeterminantHecke_invariant hp.pos _ g w,
      levelSixAnalyticJ_invariant g.property]
  · let P (w : ℍ) := (qParam 1 (w : ℂ))⁻¹ ^ (m * p) +
      if p ∣ m then (p : ℂ) * (qParam 1 (w : ℂ))⁻¹ ^ (m / p) else 0
    have hT : Tendsto (fun w : ℍ ↦ T w - P w) atImInfty (𝓝 0) :=
      tendsto_levelSixFaberHecke_sub_poles hp hc
    have hS : Tendsto (fun w : ℍ ↦ S w - P w) atImInfty (𝓝 0) := by
      have h₁ := tendsto_levelSixAnalyticFaber_sub_pole (m * p)
      by_cases hm : p ∣ m
      · have h₂ := (tendsto_levelSixAnalyticFaber_sub_pole (m / p)).const_mul (p : ℂ)
        rw [mul_zero] at h₂
        have h := h₁.add h₂
        rw [add_zero] at h
        apply h.congr'
        filter_upwards with w
        simp only [S, P, ite_eq_left hm]
        ring
      · simpa only [S, P, ite_eq_right hm, add_zero] using h₁
    have h := hT.sub hS
    rw [sub_zero] at h
    apply h.congr'
    filter_upwards with w
    change (T w - P w) - (S w - P w) = T w - S w
    ring

/-- The index-zero polynomial is the constant one, so its Hecke value is
`p+1`; it is not a cusp function. -/
theorem levelSixDeterminantHecke_levelSixFaber_zero {p : ℕ} (hp : p.Prime)
    (hc : p.Coprime 6) (z : ℍ) :
    levelSixDeterminantHecke hp.pos (levelSixFaber ℂ 0).eval z = (p : ℂ) + 1 := by
  rw [levelSixDeterminantHecke_levelSixFaber hp hc]
  simp [levelSixFaber, faberPolynomial_zero, add_comm]

end NewmanParity
