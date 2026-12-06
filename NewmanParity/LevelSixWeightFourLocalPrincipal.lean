module

public import NewmanParity.LevelSixWeightFourRational
import all NewmanParity.LevelSixOrbitMap
import all NewmanParity.LevelSixDiagonalFormTrace
import Mathlib.Tactic.FieldSimp

/-!
# Principal coefficients in the actual Hauptmodul coordinate

Passing from the local upper-half-plane coordinate to the Hauptmodul
coordinate divides the residue by the actual local degree. Both the
unramified and ramified cases use the same logarithmic derivative identity.
-/

public section

open Complex Filter Topology UpperHalfPlane
open scoped BigOperators

namespace NewmanParity

/-- The trace contribution in the Hauptmodul coordinate. The factor `2`
comes from positive adjugation; the other divisor is the actual extended
stabilizer order, including at ramification. -/
noncomputable def levelSixDeterminantWeightFourPrincipalCoeff {n : ℕ}
    (hn : 0 < n) (z : ℍ) : ℂ :=
  levelSixDeterminantWeightFourPairedSum hn z /
    (2 * (Nat.card (MulAction.stabilizer levelSixProjectiveGroup z) : ℂ))

private theorem exists_logarithmic_derivative_local_factor (z : ℍ) {m : ℕ}
    (hm : 0 < m) (horder : analyticOrderAt
      (fun w : ℂ ↦ levelSixAnalyticJ (ofComplex w) - levelSixAnalyticJ z) (z : ℂ) = m) :
    ∃ L : ℂ → ℂ, AnalyticAt ℂ L (z : ℂ) ∧ L (z : ℂ) = (m : ℂ) ∧
      (fun w : ℂ ↦ (w - (z : ℂ)) * deriv (levelSixAnalyticJ ∘ ofComplex) w) =ᶠ[𝓝 (z : ℂ)]
        (fun w ↦ (levelSixAnalyticJ (ofComplex w) - levelSixAnalyticJ z) * L w) := by
  let x : ℂ := z
  let J : ℂ → ℂ := levelSixAnalyticJ ∘ ofComplex
  let F : ℂ → ℂ := fun w ↦ J w - levelSixAnalyticJ z
  have hJ : AnalyticAt ℂ J x := analyticOnNhd_levelSixAnalyticJ x z.coe_im_pos
  have hF : AnalyticAt ℂ F x := hJ.fun_sub analyticAt_const
  obtain ⟨U, hU, hU₀, he⟩ := hF.analyticOrderAt_eq_natCast.mp horder
  let N (w : ℂ) := (m : ℂ) * U w + (w - x) * deriv U w
  have hN : AnalyticAt ℂ N x := (analyticAt_const.fun_mul hU).fun_add
    ((analyticAt_id.fun_sub analyticAt_const).fun_mul hU.deriv)
  refine ⟨fun w ↦ N w / U w, hN.fun_div hU hU₀, ?_, ?_⟩
  · change N x / U x = _
    simp [N, hU₀]
  have hj : J =ᶠ[𝓝 x] fun w ↦ (w - x) ^ m * U w + levelSixAnalyticJ z := by
    filter_upwards [he] with w hw
    change J w - levelSixAnalyticJ z = (w - x) ^ m • U w at hw
    exact sub_eq_iff_eq_add.mp (by simpa only [smul_eq_mul] using hw)
  have hdiff : ∀ᶠ w in 𝓝 x, DifferentiableAt ℂ U w :=
    hU.eventually_analyticAt.mono fun _ h ↦ h.differentiableAt
  filter_upwards [hj.deriv, he, hdiff, hU.continuousAt.eventually_ne hU₀]
    with w hw₁ hw₂ hdu hne
  have hpow := ((hasDerivAt_id w).sub_const x).pow m
  have hder := ((hpow.mul hdu.hasDerivAt).add_const (levelSixAnalyticJ z)).deriv
  change deriv (fun w ↦ (w - x) ^ m * U w + levelSixAnalyticJ z) w =
    (m : ℂ) * (w - x) ^ (m - 1) * 1 * U w + (w - x) ^ m * deriv U w at hder
  change F w = (w - x) ^ m * U w at hw₂
  change (w - x) * deriv J w = F w * (N w / U w)
  have hcancel : U w * (N w / U w) = N w := by field_simp
  rw [hw₁, hder, hw₂, mul_assoc ((w - x) ^ m) (U w), hcancel]
  rw [show (w - x) ^ m = (w - x) ^ (m - 1) * (w - x) by
    rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ m from hm)]]
  unfold N
  ring

/-- Multiplication by `J−J(z)` gives a holomorphic germ, with the exact
principal coefficient at `z`. The equality is on punctured neighborhoods;
totalized division at the pole is not used. -/
theorem exists_analyticAt_levelSixDeterminantWeightFourPrincipalCoeff {n : ℕ}
    (hn : 0 < n) (z : ℍ) :
    ∃ A : ℂ → ℂ, AnalyticAt ℂ A (z : ℂ) ∧
      A (z : ℂ) = levelSixDeterminantWeightFourPrincipalCoeff hn z ∧
      (fun w : ℂ ↦ (levelSixAnalyticJ (ofComplex w) - levelSixAnalyticJ z) *
        levelSixDeterminantWeightFourQuotient hn (ofComplex w)) =ᶠ[𝓝[≠] (z : ℂ)] A := by
  let m := Nat.card (MulAction.stabilizer levelSixProjectiveGroup z)
  have hm : 0 < m := card_levelSixProjectiveStabilizer_pos z
  obtain ⟨L, hL, hLz, hLe⟩ := exists_logarithmic_derivative_local_factor z hm
    (analyticOrderAt_levelSixAnalyticJ_eq_card_stabilizer z)
  obtain ⟨H, hH, hHz, hHe⟩ := exists_analyticAt_levelSixDeterminantWeightFourDifferential hn z
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hL₀ : L (z : ℂ) ≠ 0 := hLz ▸ hmC
  refine ⟨fun w ↦ H w / L w, hH.fun_div hL hL₀, ?_, ?_⟩
  · change H (z : ℂ) / L (z : ℂ) = _
    rw [hLz, levelSixDeterminantWeightFourPrincipalCoeff, ← hHz, mul_div_mul_left _ _ two_ne_zero]
  have hN : ∀ᶠ w in 𝓝 (z : ℂ), w ∈ upperHalfPlaneSet :=
    isOpen_upperHalfPlaneSet.mem_nhds z.coe_im_pos
  filter_upwards [hHe, hLe.filter_mono nhdsWithin_le_nhds,
    (hL.continuousAt.eventually_ne hL₀).filter_mono nhdsWithin_le_nhds,
    hN.filter_mono nhdsWithin_le_nhds] with w h₁ h₂ h₃ h₄
  let u : ℍ := ⟨w, h₄⟩
  change (w - (z : ℂ)) * levelSixDeterminantWeightFourDifferential hn (u : ℂ) = H w at h₁
  rw [levelSixDeterminantWeightFourDifferential_eq_deriv_mul_quotient, ← mul_assoc] at h₁
  change (w - (z : ℂ)) * deriv (levelSixAnalyticJ ∘ ofComplex) w = _ at h₂
  rw [show (u : ℂ) = w from rfl, h₂] at h₁
  change (levelSixAnalyticJ (ofComplex w) - levelSixAnalyticJ z) *
    levelSixDeterminantWeightFourQuotient hn (ofComplex w) = H w / L w
  apply (eq_div_iff h₃).mpr
  rw [← h₁, ofComplex_apply_of_im_pos h₄]
  ring

end NewmanParity
