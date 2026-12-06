module

public import NewmanParity.LevelSixHauptmodulCusps
import NewmanParity.LevelSixCuspBlockExpansion
public import NewmanParity.EtaTaylor
import all NewmanParity.EtaCusps
import all NewmanParity.EtaAnalytic
import all NewmanParity.EtaMultiplier
import all NewmanParity.EtaTaylor
import Mathlib.Tactic.FieldSimp

/-!
# An eta coordinate for the ordinary level-six group

The four Atkin–Lehner translates are explicit fractional-linear functions
of a single eta quotient. Their sum, with its constant term removed, is the
extended Hauptmodul used in the singular-modulus trace.
-/

public section

open Complex Filter Function.Periodic Matrix Topology UpperHalfPlane
open scoped MatrixGroups Manifold

namespace NewmanParity

/-- The level-three eta coordinate at twice the modular variable. -/
@[expose] noncomputable def levelThreeAnalyticTDouble (z : ℍ) : ℂ :=
  (ModularForm.eta (2 * (z : ℂ)) / ModularForm.eta (6 * (z : ℂ))) ^ 12

/-- The eta quotient with only the ordinary infinity cusp as its polar cusp. -/
@[expose] noncomputable def levelSixOrdinaryEta (z : ℍ) : ℂ :=
  levelThreeAnalyticTDouble z / levelSixAnalyticU z

private noncomputable def ordinaryEtaTwo (z : ℍ) : ℂ :=
  levelThreeAnalyticT z / levelSixAnalyticU z

/-- The coordinate is the eta product with exponents `−4,8,4,−8`. -/
theorem levelSixOrdinaryEta_eq_etaRatio (z : ℍ) :
    levelSixOrdinaryEta z = (ModularForm.eta (2 * (z : ℂ)) / ModularForm.eta (6 * (z : ℂ))) ^ 8 *
      (ModularForm.eta (3 * (z : ℂ)) / ModularForm.eta (z : ℂ)) ^ 4 := by
  have h₁ := ModularForm.eta_ne_zero z.coe_im_pos
  have h₂ : ModularForm.eta (2 * (z : ℂ)) ≠ 0 := by
    simpa using eta_pos_scale_ne_zero z 2 (by norm_num)
  have h₃ : ModularForm.eta (3 * (z : ℂ)) ≠ 0 := by
    simpa using eta_pos_scale_ne_zero z 3 (by norm_num)
  have h₆ : ModularForm.eta (6 * (z : ℂ)) ≠ 0 := by
    simpa using eta_pos_scale_ne_zero z 6 (by norm_num)
  unfold levelSixOrdinaryEta levelThreeAnalyticTDouble levelSixAnalyticU
  field_simp [h₁, h₂, h₃, h₆]

/-- The ordinary coordinate is invariant under actual integral level-six matrices. -/
theorem levelSixOrdinaryEta_smul (γ : SL(2, ℤ)) (hγ : (6 : ℤ) ∣ γ 1 0) (z : ℍ) :
    levelSixOrdinaryEta (γ • z) = levelSixOrdinaryEta z := by
  simp only [levelSixOrdinaryEta, levelThreeAnalyticTDouble, levelThreeAnalyticT_double_smul γ hγ,
    levelSixAnalyticU_smul γ hγ]

private theorem ordinaryEta_mul_two (z : ℍ) :
    levelSixOrdinaryEta z * ordinaryEtaTwo z = levelSixAnalyticU z := by
  have hU := levelSixAnalyticU_ne_zero z
  unfold levelSixOrdinaryEta ordinaryEtaTwo
  have hp : levelThreeAnalyticT z * levelThreeAnalyticTDouble z = levelSixAnalyticU z ^ 3 :=
    levelThreeAnalyticT_mul_double z
  rw [div_mul_div_comm, mul_comm (levelThreeAnalyticTDouble z), hp]
  field_simp

private theorem ordinaryEta_add_two (z : ℍ) :
    levelSixOrdinaryEta z + ordinaryEtaTwo z = levelSixAnalyticU z + 9 := by
  have hU := levelSixAnalyticU_ne_zero z
  unfold levelSixOrdinaryEta ordinaryEtaTwo
  have hs : levelThreeAnalyticT z + levelThreeAnalyticTDouble z =
      levelSixAnalyticU z ^ 2 + 9 * levelSixAnalyticU z := levelThreeAnalyticT_sum_double z
  rw [← add_div, add_comm (levelThreeAnalyticTDouble z), hs]
  field_simp

private theorem levelSixOrdinaryEta_ne_zero (z : ℍ) : levelSixOrdinaryEta z ≠ 0 :=
  div_ne_zero (analyticT_double_ne_zero z) (levelSixAnalyticU_ne_zero z)

private theorem ordinaryEtaTwo_ne_zero (z : ℍ) : ordinaryEtaTwo z ≠ 0 :=
  div_ne_zero (levelThreeAnalyticT_ne_zero z) (levelSixAnalyticU_ne_zero z)

private theorem levelSixOrdinaryEta_ne_one (z : ℍ) : levelSixOrdinaryEta z ≠ 1 := by
  intro h
  have hm := ordinaryEta_mul_two z
  have hs := ordinaryEta_add_two z
  rw [h, one_mul] at hm
  rw [h, hm] at hs
  have he : (1 : ℂ) = 9 := by linear_combination hs
  norm_num at he

private theorem ordinaryEtaTwo_eq_ratio (z : ℍ) :
    ordinaryEtaTwo z = (levelSixOrdinaryEta z - 9) / (levelSixOrdinaryEta z - 1) := by
  apply (eq_div_iff (sub_ne_zero.mpr (levelSixOrdinaryEta_ne_one z))).mpr
  linear_combination ordinaryEta_mul_two z - ordinaryEta_add_two z

/-- The extended eta coordinate is rational in the ordinary one. -/
theorem levelSixAnalyticU_eq_ordinaryEta (z : ℍ) :
    levelSixAnalyticU z = levelSixOrdinaryEta z * (levelSixOrdinaryEta z - 9) /
      (levelSixOrdinaryEta z - 1) := by
  rw [← ordinaryEta_mul_two z, ordinaryEtaTwo_eq_ratio z, mul_div_assoc]

private theorem ordinaryEta_atkinTwo (z : ℍ) :
    levelSixOrdinaryEta (levelSixAtkinLehnerTwo z) = ordinaryEtaTwo z := by
  simp only [levelSixOrdinaryEta, ordinaryEtaTwo, levelThreeAnalyticTDouble,
    levelThreeAnalyticT_double_atkinLehnerTwo, levelSixAnalyticU_atkinLehnerTwo]

private theorem ordinaryEta_atkinThree (z : ℍ) :
    levelSixOrdinaryEta (levelSixAtkinLehnerThree z) = 9 / levelSixOrdinaryEta z := by
  have hU := levelSixAnalyticU_ne_zero z
  have hT : levelThreeAnalyticTDouble z ≠ 0 := analyticT_double_ne_zero z
  have hd : levelThreeAnalyticTDouble (levelSixAtkinLehnerThree z) =
      3 ^ (6 : ℕ) / levelThreeAnalyticTDouble z := levelThreeAnalyticT_double_atkinLehnerThree z
  rw [levelSixOrdinaryEta, hd, levelSixAnalyticU_atkinLehnerThree, levelSixOrdinaryEta]
  field_simp [hU, hT]
  ring

/-- The ordinary coordinate at the cusp of width two. -/
theorem levelSixOrdinaryEta_atkinTwo (z : ℍ) :
    levelSixOrdinaryEta (levelSixAtkinLehnerTwo z) =
      (levelSixOrdinaryEta z - 9) / (levelSixOrdinaryEta z - 1) :=
  (ordinaryEta_atkinTwo z).trans (ordinaryEtaTwo_eq_ratio z)

/-- The ordinary coordinate at the cusp of width three. -/
theorem levelSixOrdinaryEta_atkinThree (z : ℍ) :
    levelSixOrdinaryEta (levelSixAtkinLehnerThree z) = 9 / levelSixOrdinaryEta z :=
  ordinaryEta_atkinThree z

private theorem ordinaryEta_fricke (z : ℍ) :
    levelSixOrdinaryEta (levelSixFricke z) = 9 / ordinaryEtaTwo z := by
  have hU := levelSixAnalyticU_ne_zero z
  have hT := levelThreeAnalyticT_ne_zero z
  rw [levelSixFricke_eq_atkinLehner_comp, ordinaryEta_atkinTwo]
  simp only [ordinaryEtaTwo, levelThreeAnalyticT_atkinLehnerThree,
    levelSixAnalyticU_atkinLehnerThree]
  rw [levelThreeAnalyticT_smul _ (by simp) z, levelSixAnalyticU_smul _ (by simp) z]
  field_simp [hU, hT]
  ring

/-- The ordinary coordinate at the cusp of width six. -/
theorem levelSixOrdinaryEta_fricke (z : ℍ) :
    levelSixOrdinaryEta (levelSixFricke z) =
      9 * (levelSixOrdinaryEta z - 1) / (levelSixOrdinaryEta z - 9) := by
  rw [ordinaryEta_fricke, ordinaryEtaTwo_eq_ratio, div_div_eq_mul_div]

/-- Shift by `7/2` so the sum of the four translates has zero constant at infinity. -/
@[expose] noncomputable def levelSixOrdinaryX (z : ℍ) : ℂ :=
  levelSixOrdinaryEta z - 7 / 2

/-- The sum over the four actual cusp translates is the extended Hauptmodul. -/
theorem levelSixOrdinaryX_trace (z : ℍ) :
    levelSixOrdinaryX z + levelSixOrdinaryX (levelSixAtkinLehnerTwo z) +
      levelSixOrdinaryX (levelSixAtkinLehnerThree z) + levelSixOrdinaryX (levelSixFricke z) =
      levelSixAnalyticJ z := by
  rw [levelSixOrdinaryX, levelSixOrdinaryX, levelSixOrdinaryX, levelSixOrdinaryX,
    ordinaryEta_atkinTwo, ordinaryEta_atkinThree, ordinaryEta_fricke, levelSixAnalyticJ]
  have hi : 9 / levelSixOrdinaryEta z + 9 / ordinaryEtaTwo z =
      9 + 81 / levelSixAnalyticU z := by
    rw [div_add_div _ _ (levelSixOrdinaryEta_ne_zero z) (ordinaryEtaTwo_ne_zero z),
      ordinaryEta_mul_two z, mul_comm (levelSixOrdinaryEta z) 9, ← mul_add,
      add_comm (ordinaryEtaTwo z), ordinaryEta_add_two z]
    field_simp [levelSixAnalyticU_ne_zero z]
    ring
  linear_combination ordinaryEta_add_two z + hi

/-- The analytic pole-removed coordinate at infinity. -/
@[expose] noncomputable def levelSixOrdinaryRegularEta (t : ℂ) : ℂ :=
  etaRatioAnalytic 2 t ^ 12 / levelSixRegularAnalyticU t

private theorem regularU_zero : levelSixRegularAnalyticU 0 = 1 := by
  simp [levelSixRegularAnalyticU, etaProductAnalytic]

/-- The actual eta expression has this pole-removed cusp coordinate. -/
theorem qParam_mul_levelSixOrdinaryEta (z : ℍ) :
    qParam 1 (z : ℂ) * levelSixOrdinaryEta z = levelSixOrdinaryRegularEta (qParam 1 (z : ℂ)) := by
  rw [levelSixOrdinaryEta, levelSixOrdinaryRegularEta,
    ← qParam_sq_mul_doubleLevelThreeAnalyticT z, ← qParam_mul_levelSixAnalyticU z]
  change _ = (qParam 1 (z : ℂ) ^ 2 * levelThreeAnalyticTDouble z) /
    (qParam 1 (z : ℂ) * levelSixAnalyticU z)
  field_simp [qParam_ne_zero _, levelSixAnalyticU_ne_zero z]

/-- The pole-removed coordinate is analytic with leading coefficient one. -/
theorem analyticAt_levelSixOrdinaryRegularEta :
    AnalyticAt ℂ levelSixOrdinaryRegularEta 0 :=
  ((analyticAt_etaRatioAnalytic 2 (by decide)).fun_pow 12).fun_div
    analyticAt_levelSixRegularAnalyticU (regularU_zero ▸ one_ne_zero)

/-- The ordinary coordinate has a simple pole of leading coefficient one. -/
theorem levelSixOrdinaryRegularEta_zero : levelSixOrdinaryRegularEta 0 = 1 := by
  simp [levelSixOrdinaryRegularEta, regularU_zero, etaRatioAnalytic, etaProductAnalytic]

/-- The ordinary coordinate is holomorphic on the upper half-plane. -/
theorem mdifferentiable_levelSixOrdinaryEta : MDiff levelSixOrdinaryEta := by
  apply UpperHalfPlane.mdifferentiable_iff.mpr
  intro w hw
  let z : ℍ := ⟨w, hw⟩
  have hη (k : ℝ) (hk : 0 < k) := eta_mul_differentiable hw hk
  have h₂ : DifferentiableAt ℂ (fun t : ℂ ↦ ModularForm.eta (2 * t)) w := by
    simpa using hη 2 (by norm_num)
  have h₃ : DifferentiableAt ℂ (fun t : ℂ ↦ ModularForm.eta (3 * t)) w := by
    simpa using hη 3 (by norm_num)
  have h₆ : DifferentiableAt ℂ (fun t : ℂ ↦ ModularForm.eta (6 * t)) w := by
    simpa using hη 6 (by norm_num)
  have h₆₀ : ModularForm.eta (6 * w) ≠ 0 := by
    simpa using eta_pos_scale_ne_zero z 6 (by norm_num)
  have h₁ := ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hw
  have h := (((h₂.div h₆ h₆₀).pow 8).mul
    ((h₃.div h₁ (ModularForm.eta_ne_zero hw)).pow 4)).differentiableWithinAt
      (s := upperHalfPlaneSet)
  refine h.congr (fun v hv ↦ ?_) ?_
  · rw [Function.comp_apply, ofComplex_apply_of_im_pos hv]
    exact levelSixOrdinaryEta_eq_etaRatio ⟨v, hv⟩
  · rw [Function.comp_apply, ofComplex_apply_of_im_pos hw]
    exact levelSixOrdinaryEta_eq_etaRatio ⟨w, hw⟩

private theorem deriv_regularU_zero : deriv levelSixRegularAnalyticU 0 = -4 := by
  obtain ⟨H, hH, he⟩ := levelSixRegularAnalyticJ_eventually_eq_one_add_sq
  have hconst := (((hasDerivAt_id (0 : ℂ)).pow 2).mul
    hH.differentiableAt.hasDerivAt).const_add 1
  have hzero : deriv levelSixRegularAnalyticJ 0 = 0 := by
    simpa [zero_pow (by decide : (2 : ℕ) ≠ 0)] using he.deriv_eq.trans hconst.deriv
  have hq := hasDerivAt_id (0 : ℂ)
  have hU := analyticAt_levelSixRegularAnalyticU.differentiableAt.hasDerivAt
  have h := (hU.add (hq.const_mul 4)).add (((hq.pow 2).const_mul 81).div hU
    (regularU_zero ▸ one_ne_zero))
  change HasDerivAt levelSixRegularAnalyticJ _ 0 at h
  have hd := h.deriv
  rw [hzero] at hd
  simp [regularU_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hd
  linear_combination -hd

private theorem hasDerivAt_etaRatioTwo_zero : HasDerivAt (etaRatioAnalytic 2) 0 0 := by
  have he : etaRatioAnalytic 2 = etaRatioAnalytic 1 ∘ (fun t : ℂ ↦ t ^ (2 : ℕ)) := by
    funext t
    simp [etaRatioAnalytic, ← pow_mul]
  have hq := (hasDerivAt_id (0 : ℂ)).pow 2
  have hr := (analyticAt_etaRatioAnalytic 1 one_ne_zero).differentiableAt.hasDerivAt
  have hr' : HasDerivAt (etaRatioAnalytic 1) (deriv (etaRatioAnalytic 1) 0) ((0 : ℂ) ^ 2) := by
    simpa using hr
  rw [he]
  have H := hr'.comp (h := fun t : ℂ ↦ t ^ 2) (0 : ℂ) hq
  simpa using H

/-- The ordinary eta coordinate has expansion `q⁻¹ + 4 + O(q)`. -/
theorem hasDerivAt_levelSixOrdinaryRegularEta : HasDerivAt levelSixOrdinaryRegularEta 4 0 := by
  have hr := hasDerivAt_etaRatioTwo_zero.pow 12
  have hU := analyticAt_levelSixRegularAnalyticU.differentiableAt.hasDerivAt
  have h := hr.div hU (regularU_zero ▸ one_ne_zero)
  change HasDerivAt levelSixOrdinaryRegularEta _ 0 at h
  simpa [regularU_zero, deriv_regularU_zero, etaRatioAnalytic, etaProductAnalytic] using h

/-- After the extended normalization, the constant term at infinity is `1/2`. -/
theorem tendsto_levelSixOrdinaryX_sub_pole :
    Tendsto (fun z : ℍ ↦ levelSixOrdinaryX z - (qParam 1 (z : ℂ))⁻¹) atImInfty (𝓝 (1 / 2)) := by
  let q (z : ℍ) := qParam 1 (z : ℂ)
  have hq : Tendsto q atImInfty (𝓝[≠] (0 : ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨qParam_tendsto_atImInfty zero_lt_one,
      .of_forall fun z ↦ qParam_ne_zero _⟩
  have ht := (hasDerivAt_levelSixOrdinaryRegularEta.tendsto_slope.comp hq).sub_const (7 / 2)
  rw [show (4 : ℂ) - 7 / 2 = 1 / 2 by norm_num] at ht
  apply ht.congr'
  filter_upwards with z
  change slope levelSixOrdinaryRegularEta 0 (q z) - 7 / 2 = levelSixOrdinaryX z - (q z)⁻¹
  rw [slope_def_field, sub_zero, levelSixOrdinaryRegularEta_zero,
    ← qParam_mul_levelSixOrdinaryEta z, levelSixOrdinaryX]
  change (q z * levelSixOrdinaryEta z - 1) / q z - 7 / 2 =
    levelSixOrdinaryEta z - 7 / 2 - (q z)⁻¹
  have hqz : q z ≠ 0 := qParam_ne_zero _
  field_simp [hqz]
  ring

/-- Constant value of the three finite ordinary cusps, in the order
of widths `2,3,6`. -/
@[expose] noncomputable def levelSixOrdinaryFiniteCuspValue (i : Fin 3) : ℂ :=
  ![-5 / 2, -7 / 2, 11 / 2] i

/-- The regular factor of `x−x(cusp)` at each of the three finite cusps. -/
@[expose] noncomputable def levelSixOrdinaryFiniteCuspFactor (i : Fin 3) (t : ℂ) : ℂ :=
  ![-8 / (levelSixOrdinaryRegularEta t - t), 9 / levelSixOrdinaryRegularEta t,
    72 / (levelSixOrdinaryRegularEta t - 9 * t)] i

/-- At each finite cusp the regular factor is analytic and nonzero at the origin. -/
theorem analyticAt_levelSixOrdinaryFiniteCuspFactor (i : Fin 3) :
    AnalyticAt ℂ (levelSixOrdinaryFiniteCuspFactor i) 0 ∧
      levelSixOrdinaryFiniteCuspFactor i 0 = ![-8, 9, 72] i := by
  have hA := analyticAt_levelSixOrdinaryRegularEta
  fin_cases i
  · exact ⟨analyticAt_const.fun_div (hA.fun_sub analyticAt_id) (by
      simp [levelSixOrdinaryRegularEta_zero]), by
      simp [levelSixOrdinaryFiniteCuspFactor, levelSixOrdinaryRegularEta_zero]⟩
  · exact ⟨analyticAt_const.fun_div hA (by simp [levelSixOrdinaryRegularEta_zero]), by
      simp [levelSixOrdinaryFiniteCuspFactor, levelSixOrdinaryRegularEta_zero]⟩
  · exact ⟨analyticAt_const.fun_div
      (hA.fun_sub (analyticAt_const.fun_mul analyticAt_id)) (by
        simp [levelSixOrdinaryRegularEta_zero]), by
      simp [levelSixOrdinaryFiniteCuspFactor, levelSixOrdinaryRegularEta_zero]⟩

/-- All three width-one cusp charts for the ordinary coordinate, before
substitution of the ordinary relative widths `2,3,6`. -/
theorem levelSixOrdinaryX_finiteCuspCharts (z : ℍ) :
    let q := qParam 1 (z : ℂ)
    (levelSixOrdinaryX (levelSixAtkinLehnerTwo z) =
      levelSixOrdinaryFiniteCuspValue 0 + q * levelSixOrdinaryFiniteCuspFactor 0 q) ∧
    (levelSixOrdinaryX (levelSixAtkinLehnerThree z) =
      levelSixOrdinaryFiniteCuspValue 1 + q * levelSixOrdinaryFiniteCuspFactor 1 q) ∧
    (levelSixOrdinaryX (levelSixFricke z) =
      levelSixOrdinaryFiniteCuspValue 2 + q * levelSixOrdinaryFiniteCuspFactor 2 q) := by
  let t := qParam 1 (z : ℂ)
  let x := levelSixOrdinaryEta z
  let R := levelSixOrdinaryRegularEta t
  have hR : R = t * x := (qParam_mul_levelSixOrdinaryEta z).symm
  have hx : x ≠ 0 := levelSixOrdinaryEta_ne_zero z
  have hx₁ : x - 1 ≠ 0 := sub_ne_zero.mpr (levelSixOrdinaryEta_ne_one z)
  have hx₉ : x - 9 ≠ 0 := by
    intro he
    apply ordinaryEtaTwo_ne_zero z
    rw [ordinaryEtaTwo_eq_ratio, show levelSixOrdinaryEta z - 9 = 0 from he, zero_div]
  have hq : t ≠ 0 := qParam_ne_zero _
  rw [levelSixOrdinaryX, levelSixOrdinaryX, levelSixOrdinaryX,
    levelSixOrdinaryEta_atkinTwo, levelSixOrdinaryEta_atkinThree, levelSixOrdinaryEta_fricke]
  change (x - 9) / (x - 1) - 7 / 2 = -5 / 2 + t * (-8 / (R - t)) ∧
    9 / x - 7 / 2 = -7 / 2 + t * (9 / R) ∧
    9 * (x - 1) / (x - 9) - 7 / 2 = 11 / 2 + t * (72 / (R - 9 * t))
  have h₁ : R - t = t * (x - 1) := by rw [hR]; ring
  have h₉ : R - 9 * t = t * (x - 9) := by rw [hR]; ring
  constructor
  · rw [h₁]
    field_simp [hx₁, hq]
    ring
  constructor
  · rw [hR]
    field_simp [hx, hq]
    ring
  · rw [h₉]
    field_simp [hx₉, hq]
    ring

end NewmanParity
