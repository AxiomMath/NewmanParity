module

public import NewmanParity.EtaCusps
import all NewmanParity.EtaCusps
import all NewmanParity.EtaAnalytic
import Mathlib.Tactic.Ring

/-!
# Cusp coordinates of the level-six trace function

The existing four cusp representatives express every translate of the
actual eta expression in a coordinate of width dividing six. The polar
coefficient in that coordinate is one.
-/

public section

open Complex Filter UpperHalfPlane ModularGroup
open scoped MatrixGroups ModularForm Manifold Topology UpperHalfPlane

namespace NewmanParity

private noncomputable def inverseCuspWidth (w : ℕ) (hw : 0 < w) : {a : ℝ // 0 < a} :=
  ⟨(w : ℝ)⁻¹, inv_pos.mpr (by exact_mod_cast hw)⟩

private theorem levelSixAnalyticJ_fricke (z : ℍ) : levelSixAnalyticJ (levelSixFricke z) =
    levelSixAnalyticJ z := by
  rw [levelSixFricke_eq_atkinLehner_comp, levelSixAnalyticJ_atkinLehnerTwo,
    levelSixAnalyticJ_atkinLehnerThree]
  exact levelSixAnalyticJ_smul T (by simp) z

/-- The width of the four ordinary level-six cusps, in the order
infinity, zero, one-third, and one-half. -/
@[expose] def levelSixCuspWidth (i : Fin 4) : ℕ := ![1, 6, 2, 3] i

private theorem levelSixCuspWidth_pos (i : Fin 4) : 0 < levelSixCuspWidth i := by
  decide +revert

private theorem levelSixCuspWidth_dvd (i : Fin 4) : levelSixCuspWidth i ∣ 6 := by
  decide +revert

private theorem levelSixAnalyticJ_cuspRepresentative_width (i : Fin 4) (z : ℍ) :
    levelSixAnalyticJ (cuspRepresentative i • z) =
      levelSixAnalyticJ (inverseCuspWidth (levelSixCuspWidth i)
        (levelSixCuspWidth_pos i) • z) := by
  fin_cases i
  · change levelSixAnalyticJ ((1 : SL(2, ℤ)) • z) =
      levelSixAnalyticJ (inverseCuspWidth 1 (by decide) • z)
    have hz : inverseCuspWidth 1 (by decide) • z = z := by
      apply UpperHalfPlane.ext
      simp [coe_pos_real_smul, inverseCuspWidth]
    rw [one_smul, hz]
  · change levelSixAnalyticJ (S • z) =
      levelSixAnalyticJ (inverseCuspWidth 6 (by decide) • z)
    rw [cuspS_smul, levelSixAnalyticJ_fricke]
    simp [sixthScale, inverseCuspWidth, one_div]
  · change levelSixAnalyticJ (cuspTwoMatrix • z) =
      levelSixAnalyticJ (inverseCuspWidth 2 (by decide) • z)
    rw [cuspTwoMatrix_smul, levelSixAnalyticJ_atkinLehnerTwo]
    simp [halfScale, inverseCuspWidth, one_div]
  · change levelSixAnalyticJ (cuspThreeMatrix • z) =
      levelSixAnalyticJ (inverseCuspWidth 3 (by decide) • z)
    rw [cuspThreeMatrix_smul, levelSixAnalyticJ_atkinLehnerThree]
    simp [thirdScale, inverseCuspWidth, one_div]

private theorem levelSixAnalyticJ_cuspRepresentative (i : Fin 4) :
    ∃ w : ℕ, ∃ hw : 0 < w, w ∣ 6 ∧ ∀ z : ℍ,
      levelSixAnalyticJ (cuspRepresentative i • z) =
        levelSixAnalyticJ (inverseCuspWidth w hw • z) :=
  ⟨levelSixCuspWidth i, levelSixCuspWidth_pos i, levelSixCuspWidth_dvd i,
    levelSixAnalyticJ_cuspRepresentative_width i⟩

/-- The level-six Hauptmodul is holomorphic on the upper half-plane. -/
theorem mdifferentiable_levelSixAnalyticJ : MDiff levelSixAnalyticJ := by
  have hU : MDiff levelSixAnalyticU := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    let U (z : ℂ) := (ModularForm.eta z * ModularForm.eta (2 * z) /
      (ModularForm.eta (3 * z) * ModularForm.eta (6 * z))) ^ (4 : ℕ)
    apply DifferentiableOn.congr (f := U)
    · intro z hz
      have h₁ := ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hz
      have h₂ : DifferentiableAt ℂ (fun w : ℂ ↦ ModularForm.eta (2 * w)) z := by
        simpa only [ofReal_ofNat] using eta_mul_differentiable hz (by norm_num : (0 : ℝ) < 2)
      have h₃ : DifferentiableAt ℂ (fun w : ℂ ↦ ModularForm.eta (3 * w)) z := by
        simpa only [ofReal_ofNat] using eta_mul_differentiable hz (by norm_num : (0 : ℝ) < 3)
      have h₆ : DifferentiableAt ℂ (fun w : ℂ ↦ ModularForm.eta (6 * w)) z := by
        simpa only [ofReal_ofNat] using eta_mul_differentiable hz (by norm_num : (0 : ℝ) < 6)
      let τ : ℍ := ⟨z, hz⟩
      have h₃' : ModularForm.eta (3 * z) ≠ 0 := by
        simpa only [ofReal_ofNat] using eta_pos_scale_ne_zero τ 3 (by norm_num)
      have h₆' : ModularForm.eta (6 * z) ≠ 0 := by
        simpa only [ofReal_ofNat] using eta_pos_scale_ne_zero τ 6 (by norm_num)
      exact ((((h₁.mul h₂).div (h₃.mul h₆) (mul_ne_zero h₃' h₆')).pow 4).differentiableWithinAt)
    · intro z hz
      simp only [Function.comp_apply, levelSixAnalyticU, ofComplex_apply_of_im_pos hz, U]
  exact (hU.add mdifferentiable_const).add (mdifferentiable_const.div hU levelSixAnalyticU_ne_zero)

/-- At infinity, multiplication by the cusp parameter cancels the simple pole,
with leading coefficient one, independently of the subtracted constant. -/
theorem tendsto_qParam_mul_levelSixAnalyticJ_sub (c : ℂ) :
    Tendsto (fun z : ℍ ↦ Function.Periodic.qParam 1 (z : ℂ) * (levelSixAnalyticJ z - c))
      atImInfty (𝓝 1) := by
  let q (z : ℍ) := Function.Periodic.qParam 1 (z : ℂ)
  let A (z : ℍ) := levelSixRegularAnalyticU (q z)
  have hq : Tendsto q atImInfty (𝓝 0) := qParam_tendsto_atImInfty one_pos
  have hA₀ : levelSixRegularAnalyticU 0 = 1 := by
    simp [levelSixRegularAnalyticU, etaProductAnalytic]
  have hA : Tendsto A atImInfty (𝓝 1) := by
    simpa only [A, Function.comp_def, hA₀] using
      analyticAt_levelSixRegularAnalyticU.continuousAt.tendsto.comp hq
  have h := ((hA.add (hq.const_mul (4 : ℂ))).add
      (((hq.pow 2).const_mul (81 : ℂ)).div hA one_ne_zero)).sub (hq.mul_const c)
  have hlim : Tendsto (fun z ↦ A z + 4 * q z + 81 * q z ^ (2 : ℕ) / A z - q z * c)
      atImInfty (𝓝 1) := by simpa only [mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div,
        add_zero, zero_mul, sub_zero, Pi.div_apply] using h
  apply hlim.congr'
  filter_upwards with z
  rw [mul_sub, qParam_mul_levelSixAnalyticJ]

private theorem qParam_inverseCuspWidth_translate (w : ℕ) (hw : 0 < w) (j : ℤ) (z : ℍ) :
    Function.Periodic.qParam 1 ((inverseCuspWidth w hw • (T ^ j • z) : ℍ) : ℂ) =
      Function.Periodic.qParam w ((z : ℂ) + (j : ℂ)) := by
  simp only [coe_pos_real_smul, inverseCuspWidth, Complex.real_smul, ofReal_inv, ofReal_natCast,
    modular_T_zpow_smul, coe_vadd, ofReal_intCast, Function.Periodic.qParam, ofReal_one, div_one]
  congr 1
  simp only [div_eq_mul_inv]
  ring

/-- The exact ordinary cusp coordinates for every modular translate of the
actual Hauptmodul. The auxiliary point is in the width-one coordinate. -/
theorem exists_levelSixAnalyticJ_cusp_scale (γ : SL(2, ℤ)) :
    ∃ w : ℕ, 0 < w ∧ w ∣ 6 ∧ ∃ j : ℤ, ∀ z : ℍ, ∃ v : ℍ,
      levelSixAnalyticJ (γ • z) = levelSixAnalyticJ v ∧
      Function.Periodic.qParam 1 (v : ℂ) =
        Function.Periodic.qParam w ((z : ℂ) + (j : ℂ)) := by
  obtain ⟨g, i, j, hg, rfl⟩ := cusp_decomposition γ
  obtain ⟨w, hw, hdiv, he⟩ := levelSixAnalyticJ_cuspRepresentative i
  refine ⟨w, hw, hdiv, j, fun z ↦ ⟨inverseCuspWidth w hw • (T ^ j • z), ?_, ?_⟩⟩
  · rw [mul_smul, mul_smul, levelSixAnalyticJ_smul g hg, he]
  · exact qParam_inverseCuspWidth_translate w hw j z

/-- Every integral modular translate has a simple pole in the corresponding
cusp coordinate. The positive width and translation are constructed from
the existing `Γ₀(6)` cusp decomposition. -/
theorem levelSixAnalyticJ_cusp_leading_one (γ : SL(2, ℤ)) :
    ∃ w : ℕ, 0 < w ∧ w ∣ 6 ∧ ∃ j : ℤ, ∀ c : ℂ,
      Tendsto (fun z : ℍ ↦ Function.Periodic.qParam w ((z : ℂ) + (j : ℂ)) *
        (levelSixAnalyticJ (γ • z) - c)) atImInfty (𝓝 1) := by
  obtain ⟨g, i, j, hg, rfl⟩ := cusp_decomposition γ
  obtain ⟨w, hw, hd, he⟩ := levelSixAnalyticJ_cuspRepresentative i
  refine ⟨w, hw, hd, j, fun c ↦ ?_⟩
  let R (z : ℍ) := inverseCuspWidth w hw • (T ^ j • z)
  have hR : Tendsto R atImInfty atImInfty :=
    (tendsto_pos_real_smul_atImInfty (inverseCuspWidth w hw)).comp
      (tendsto_T_zpow_atImInfty j)
  have h := (tendsto_qParam_mul_levelSixAnalyticJ_sub c).comp hR
  apply h.congr'
  filter_upwards with z
  change Function.Periodic.qParam 1 (R z : ℂ) * (levelSixAnalyticJ (R z) - c) = _
  rw [mul_smul, mul_smul, levelSixAnalyticJ_smul g hg, he, ← qParam_inverseCuspWidth_translate w hw]

/-- The actual absolute value tends to infinity at every integral modular cusp. -/
theorem tendsto_norm_levelSixAnalyticJ_cusp (γ : SL(2, ℤ)) :
    Tendsto (fun z : ℍ ↦ ‖levelSixAnalyticJ (γ • z)‖) atImInfty atTop := by
  obtain ⟨w, hw, _, j, hγ⟩ := levelSixAnalyticJ_cusp_leading_one γ
  let q (z : ℍ) := Function.Periodic.qParam w ((z : ℂ) + (j : ℂ))
  have he : q = (fun z : ℍ ↦ Function.Periodic.qParam w ((T ^ j • z : ℍ) : ℂ)) := by
    funext z
    simp only [q, modular_T_zpow_smul, coe_vadd, Complex.ofReal_intCast, add_comm]
  have hq : Tendsto q atImInfty (𝓝 0) := by
    rw [he]
    exact (qParam_tendsto_atImInfty (by exact_mod_cast hw)).comp (tendsto_T_zpow_atImInfty j)
  have hnorm : Tendsto (fun z : ℍ ↦ ‖q z * levelSixAnalyticJ (γ • z)‖) atImInfty (𝓝 1) := by
    simpa only [q, sub_zero, norm_one] using (hγ 0).norm
  apply tendsto_atTop.2
  intro b
  let M : ℝ := max b 1
  have hM : 0 < M := zero_lt_one.trans_le (le_max_right b 1)
  have hsmall : ∀ᶠ z : ℍ in atImInfty, ‖q z‖ < 1 / (2 * M) := by
    have hh := hq.norm.eventually_lt tendsto_const_nhds (by
      rw [norm_zero]; positivity : ‖(0 : ℂ)‖ < 1 / (2 * M))
    exact hh
  have hlarge : ∀ᶠ z : ℍ in atImInfty, (1 / 2 : ℝ) < ‖q z * levelSixAnalyticJ (γ • z)‖ :=
    tendsto_const_nhds.eventually_lt hnorm (by norm_num)
  filter_upwards [hsmall, hlarge] with z hs hl
  apply (le_max_left b 1).trans
  by_contra! hn
  have hp : ‖q z‖ * ‖levelSixAnalyticJ (γ • z)‖ ≤ 1 / (2 * M) * M :=
    mul_le_mul hs.le hn.le (norm_nonneg _) (by positivity)
  rw [norm_mul] at hl
  have heq : 1 / (2 * M) * M = (1 / 2 : ℝ) := by field_simp [hM.ne']
  exact hl.not_ge (hp.trans_eq heq)

end NewmanParity
