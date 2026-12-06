module

public import NewmanParity.TraceCuspGerm
import Mathlib.Analysis.Analytic.Order

/-!
# The actual analytic Faber polar part

The Laurent identity for the normalized Faber polynomial is a local
analytic statement at the cusp: the difference from its single polar
monomial extends analytically and has zero constant term.
-/

public section

open Filter Function Function.Periodic PowerSeries UpperHalfPlane
open scoped BigOperators LaurentSeries Topology

namespace NewmanParity

private theorem normalizedTraceSeries_levelSixFaber (m : ℕ) :
    ∃ B : PowerSeries ℂ, B.constantCoeff = 0 ∧
      normalizedTraceSeries (levelSixFaber ℂ m) = 1 + X ^ m * B := by
  obtain ⟨B, hB, hpol⟩ := eval₂_levelSixFaber_polar ℂ m
  have hdeg : (levelSixFaber ℂ m).natDegree = m :=
    (faberPolynomial_monic_natDegree (levelSixRegular ℂ) (constantCoeff_levelSixRegular ℂ) m).2
  refine ⟨B, hB, HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := ℂ) ?_⟩
  rw [coe_normalizedTraceSeries_eq, hdeg, hpol]
  simp only [mul_add, map_add, map_mul, map_pow, map_one]
  congr 1
  rw [HahnSeries.ofPowerSeries_X, ← mul_pow, HahnSeries.single_mul_single]
  simp [HahnSeries.single_zero_one]

/-- The genuine Faber value differs from `q⁻ᵐ` by an analytic cusp germ
with zero constant coefficient. This also holds at `m=0`, when the
polynomial and the monomial are both the constant one. -/
theorem exists_levelSixAnalyticFaber_cuspRemainder (m : ℕ) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H 0 ∧
      ∀ᶠ z : ℍ in atImInfty,
        (levelSixFaber ℂ m).eval (levelSixAnalyticJ z) - (qParam 1 (z : ℂ))⁻¹ ^ m =
          qParam 1 (z : ℂ) * H (qParam 1 (z : ℂ)) := by
  let P := levelSixFaber ℂ m
  let f (q : ℂ) := normalizedTraceGerm P q - 1
  have hd : P.natDegree = m :=
    (faberPolynomial_monic_natDegree (levelSixRegular ℂ) (constantCoeff_levelSixRegular ℂ) m).2
  have hf : AnalyticAt ℂ f 0 := (analyticAt_normalizedTraceGerm P).fun_sub analyticAt_const
  obtain ⟨B, hB, hnorm⟩ := normalizedTraceSeries_levelSixFaber m
  have hTaylor : complexTaylor f = X ^ m * B := by
    have h := complexTaylor_add (analyticAt_normalizedTraceGerm P)
      (analyticAt_const (v := (-1 : ℂ)) (x := (0 : ℂ)))
    change complexTaylor f = _ at h
    rw [complexTaylor_normalizedTraceGerm, hnorm] at h
    have h₁ : complexTaylor (fun _ : ℂ ↦ (-1 : ℂ)) = -1 := by
      simpa using complexTaylor_eval (Polynomial.C (-1 : ℂ))
    rw [h₁] at h
    linear_combination h
  have horder : ((m + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt f 0 := by
    apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hf).mpr
    intro k hk
    have h := congrArg (PowerSeries.coeff k) hTaylor
    rw [coeff_complexTaylor, PowerSeries.coeff_X_pow_mul'] at h
    by_cases hk' : m ≤ k
    · have he : k = m := by omega
      subst k
      simp only [le_refl, ↓reduceIte, Nat.sub_self, coeff_zero_eq_constantCoeff_apply, hB] at h
      exact (div_eq_zero_iff.mp h).resolve_right (by exact_mod_cast Nat.factorial_ne_zero m)
    · rw [ite_eq_right hk'] at h
      exact (div_eq_zero_iff.mp h).resolve_right (by exact_mod_cast Nat.factorial_ne_zero k)
  obtain ⟨H, hH, hloc⟩ := (natCast_le_analyticOrderAt hf).mp horder
  refine ⟨H, hH, ?_⟩
  have hq : Tendsto (fun z : ℍ ↦ qParam 1 (z : ℂ)) atImInfty (𝓝 0) :=
    qParam_tendsto_atImInfty one_pos
  filter_upwards [hq.eventually hloc] with z hz
  let q := qParam 1 (z : ℂ)
  have hq₀ : q ≠ 0 := qParam_ne_zero _
  change normalizedTraceGerm P (qParam 1 (z : ℂ)) - 1 = (q - 0) ^ (m + 1) • H q at hz
  rw [normalizedTraceGerm_qParam, hd] at hz
  simp only [levelSixTraceArgument, ofComplex_apply, sub_zero, smul_eq_mul] at hz
  change P.eval (levelSixAnalyticJ z) - q⁻¹ ^ m = q * H q
  apply mul_left_cancel₀ (pow_ne_zero m hq₀)
  rw [mul_sub, ← mul_pow, mul_inv_cancel₀ hq₀, one_pow, ← mul_assoc, ← pow_succ]
  exact hz

/-- The complete polar part may be subtracted before taking the cusp limit. -/
theorem tendsto_levelSixAnalyticFaber_sub_pole (m : ℕ) :
    Tendsto (fun z : ℍ ↦ (levelSixFaber ℂ m).eval (levelSixAnalyticJ z) -
      (qParam 1 (z : ℂ))⁻¹ ^ m) atImInfty (𝓝 0) := by
  obtain ⟨H, hH, hloc⟩ := exists_levelSixAnalyticFaber_cuspRemainder m
  have hq : Tendsto (fun z : ℍ ↦ qParam 1 (z : ℂ)) atImInfty (𝓝 0) :=
    qParam_tendsto_atImInfty one_pos
  have ht := hq.mul (hH.continuousAt.tendsto.comp hq)
  rw [zero_mul] at ht
  exact ht.congr' (hloc.mono fun _ h ↦ h.symm)

end NewmanParity
