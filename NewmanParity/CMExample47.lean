module

public import NewmanParity.LevelSixOrientedTraces
public import NewmanParity.LevelThreeJ
import all NewmanParity.CMExample23
import all NewmanParity.LevelSixOrdinaryEta
import all NewmanParity.AnalyticTraceSlash
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The degree-twelve self-isogeny at discriminant minus forty-seven

A shear in the ordinary level-six group adjusts the leading coefficient
for the degree-twelve self-isogeny. The required middle coefficient modulo
twenty-four then follows from the discriminant.
-/

public section

open Matrix UpperHalfPlane
open scoped MatrixGroups

namespace NewmanParity

/-- At each actual orientation-one period for `-47` there is a representative
of the same classical modulus with leading coefficient divisible by twelve. -/
theorem exists_levelTwelve_rep_discriminant47 (Q : LevelSixOrientedCMForm 47 1) :
    ∃ R : PositiveCMForm 47, (12 : ℤ) ∣ R.a ∧ (R.b : ZMod 12) = 1 ∧
      modularJ (R.point (by decide)) = modularJ (Q.val.point (by decide)) := by
  let R := Q.val.toPositiveCMForm
  have hβ : (R.b : ZMod 12) = ((1 : ℤ) : ZMod 12) := Q.property
  by_cases ha : (12 : ℤ) ∣ R.a
  · exact ⟨R, ha, hβ, by rw [LevelSixCMForm.point_toPositiveCMForm]⟩
  let γ : SL(2, ℤ) := ⟨!![1, 0; 6, 1], by norm_num [Matrix.det_fin_two_of]⟩
  let S := R.slTransform (by decide : 0 < 47) γ
  have hSa : S.a = R.a - 6 * R.b + 36 * R.c := by
    rw [PositiveCMForm.slTransform_a]
    change R.a * (1 : ℤ) ^ 2 + R.b * 1 * (-6) + R.c * 6 ^ 2 = _
    ring
  have hSb : S.b = R.b - 12 * R.c := by
    rw [PositiveCMForm.slTransform_b]
    change -(2 * R.a * (1 : ℤ) * 0) + R.b * (1 * 1 + 0 * 6) - 2 * R.c * 6 * 1 = _
    ring
  obtain ⟨u, hu⟩ := Q.val.level
  change R.a = 6 * u at hu
  obtain ⟨v, hv⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hβ
  change 1 - R.b = 12 * v at hv
  refine ⟨S, ?_, ?_, ?_⟩
  · rw [hSa]
    have hua : ¬ (2 : ℤ) ∣ u := by
      intro h
      obtain ⟨w, hw⟩ := h
      exact ha ⟨w, by omega⟩
    refine ⟨u / 2 + 6 * v + 3 * R.c, ?_⟩
    omega
  · change (S.b : ZMod 12) = ((1 : ℤ) : ZMod 12)
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr
    refine ⟨v + R.c, ?_⟩
    rw [hSb]
    omega
  · rw [PositiveCMForm.point_slTransform, modularJ_smul, LevelSixCMForm.point_toPositiveCMForm]

/-- The classical invariant at an actual `-47` form of the indicated level
is unchanged upon scaling by twelve. -/
theorem modularJ_scaleTwelve_point_discriminant47 (R : PositiveCMForm 47)
    (ha : (12 : ℤ) ∣ R.a) (hb : (R.b : ZMod 12) = 1) :
    modularJ (scalePoint 12 (by decide) (R.point (by decide))) =
      modularJ (R.point (by decide)) := by
  let z := R.point (by decide : 0 < 47)
  obtain ⟨l, hl⟩ := ha
  have hb' : (R.b : ZMod 12) = ((1 : ℤ) : ZMod 12) := hb
  obtain ⟨v, hv⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hb'
  change 1 - R.b = 12 * v at hv
  have hD : R.b ^ 2 - 4 * R.a * R.c = -47 := R.disc
  have he : 24 * v = 24 * (2 * (1 + 3 * v ^ 2 - l * R.c)) := by
    rw [hl, show R.b = 1 - 12 * v by omega] at hD
    linear_combination -hD
  let k := 1 + 3 * v ^ 2 - l * R.c
  have hbk : R.b = 1 - 24 * k := by
    change 24 * v = 24 * (2 * k) at he
    omega
  let γ : SL(2, ℤ) := ⟨!![k, -R.c; l, 1 - 12 * k], by
    rw [Matrix.det_fin_two_of]
    apply mul_left_cancel₀ (by decide : (48 : ℤ) ≠ 0)
    rw [hl, hbk] at hD
    linear_combination -hD⟩
  have hγ : γ • scalePoint 12 (by decide) z = z := by
    apply UpperHalfPlane.ext
    rw [← integralMoebius_coe, integralMoebius]
    apply (div_eq_iff (UpperHalfPlane.denom_ne_zero γ (scalePoint 12 (by decide) z))).mpr
    have hz := R.point_quadratic (by decide : 0 < 47)
    change (R.a : ℂ) * (z : ℂ) ^ 2 + (R.b : ℂ) * (z : ℂ) + (R.c : ℂ) = 0 at hz
    rw [hl, hbk] at hz
    simp only [Int.cast_mul, Int.cast_sub, Int.cast_ofNat, Int.cast_one] at hz
    simp only [UpperHalfPlane.num, UpperHalfPlane.denom, coe_scalePoint, Nat.cast_ofNat]
    change (k : ℂ) * (12 * (z : ℂ)) + ((-R.c : ℤ) : ℂ) =
      (z : ℂ) * ((l : ℂ) * (12 * (z : ℂ)) + ((1 - 12 * k : ℤ) : ℂ))
    push_cast
    linear_combination -hz
  calc
    modularJ (scalePoint 12 (by decide) z) = modularJ (γ • scalePoint 12 (by decide) z) :=
      (modularJ_smul γ _).symm
    _ = modularJ z := congrArg modularJ hγ

private theorem levelThreeCoordinate_eq_source (z : ℍ) :
    levelThreeAnalyticT z =
      levelSixOrdinaryEta z * (levelSixOrdinaryEta z - 9) ^ 2 /
        (levelSixOrdinaryEta z - 1) ^ 2 := by
  have h := (div_eq_iff (levelSixAnalyticU_ne_zero z)).mp
    (show levelThreeAnalyticT z / levelSixAnalyticU z = _ from ordinaryEtaTwo_eq_ratio z)
  rw [h, levelSixAnalyticU_eq_ordinaryEta]
  field_simp [sub_ne_zero.mpr (levelSixOrdinaryEta_ne_one z)]

private theorem levelThreeCoordinate_eq_target (z : ℍ) :
    levelThreeAnalyticT (scalePoint 2 (by decide) z) =
      levelSixOrdinaryEta z ^ 2 * (levelSixOrdinaryEta z - 9) / (levelSixOrdinaryEta z - 1) := by
  have ht : levelThreeAnalyticT (scalePoint 2 (by decide) z) =
      levelThreeAnalyticTDouble z := by
    rw [levelThreeAnalyticT, levelThreeAnalyticTDouble]
    simp only [coe_scalePoint, Nat.cast_ofNat]
    rw [show (3 : ℂ) * (2 * (z : ℂ)) = 6 * (z : ℂ) by ring]
  have hs := (div_eq_iff (levelSixAnalyticU_ne_zero z)).mp
    (show levelThreeAnalyticTDouble z / levelSixAnalyticU z = levelSixOrdinaryEta z from rfl)
  rw [ht, hs, levelSixAnalyticU_eq_ordinaryEta]
  ring

private theorem levelTwelveCoord_alternatives (z : ℍ) :
    let x := levelSixOrdinaryEta z
    let y := levelSixOrdinaryEta (scalePoint 2 (by decide) z)
    (x - 1) * y - (x - 9) = 0 ∨ y ^ 2 - (x ^ 2 - 8 * x + 9) * y + x ^ 2 = 0 := by
  let x := levelSixOrdinaryEta z
  let v := scalePoint 2 (by decide) z
  let y := levelSixOrdinaryEta v
  have h := (levelThreeCoordinate_eq_source v).symm.trans (levelThreeCoordinate_eq_target z)
  have hxy := (div_eq_div_iff (pow_ne_zero 2 (sub_ne_zero.mpr (levelSixOrdinaryEta_ne_one v)))
    (sub_ne_zero.mpr (levelSixOrdinaryEta_ne_one z))).mp h
  change y * (y - 9) ^ 2 * (x - 1) = x ^ 2 * (x - 9) * (y - 1) ^ 2 at hxy
  apply mul_eq_zero.mp
  linear_combination hxy

private theorem exists_levelTwelve_parameter {x y : ℂ} (hx : x - 1 ≠ 0)
    (h : y ^ 2 - (x ^ 2 - 8 * x + 9) * y + x ^ 2 = 0) :
    ∃ w : ℂ, w - 1 ≠ 0 ∧ w + 1 ≠ 0 ∧
      x = (w ^ 2 - 9) / (w ^ 2 - 1) ∧ y = (w + 3) ^ 2 / (w - 1) ^ 2 := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq ((x - 9) / (x - 1)) (by decide : 0 < 2)
  have H := (eq_div_iff hx).mp hw
  have h₁ : w - 1 ≠ 0 := by
    intro he
    rw [sub_eq_zero.mp he] at H
    have hn : (1 : ℂ) = 9 := by linear_combination -H
    norm_num at hn
  have h₂ : w + 1 ≠ 0 := by
    intro he
    rw [eq_neg_of_add_eq_zero_left he] at H
    have hn : (1 : ℂ) = 9 := by linear_combination -H
    norm_num at hn
  have hd : w ^ 2 - 1 ≠ 0 := by
    rw [show w ^ 2 - 1 = (w - 1) * (w + 1) by ring]
    exact mul_ne_zero h₁ h₂
  have hxw : x = (w ^ 2 - 9) / (w ^ 2 - 1) :=
    (eq_div_iff hd).mpr (by linear_combination H)
  have hfac : y ^ 2 - (x ^ 2 - 8 * x + 9) * y + x ^ 2 =
      (y - (w + 3) ^ 2 / (w - 1) ^ 2) * (y - (w - 3) ^ 2 / (w + 1) ^ 2) := by
    rw [hxw, show w ^ 2 - 1 = (w - 1) * (w + 1) by ring]
    field_simp
    ring
  rw [hfac] at h
  rcases mul_eq_zero.mp h with ha | hb
  · exact ⟨w, h₁, h₂, hxw, sub_eq_zero.mp ha⟩
  · have hm₁ : -w - 1 ≠ 0 := by
      rw [show -w - 1 = -(w + 1) by ring]
      exact neg_ne_zero.mpr h₂
    have hm₂ : -w + 1 ≠ 0 := by
      rw [show -w + 1 = -(w - 1) by ring]
      exact neg_ne_zero.mpr h₁
    refine ⟨-w, hm₁, hm₂, ?_, ?_⟩
    · simpa only [neg_sq] using hxw
    · rw [show -w + 3 = -(w - 3) by ring, show -w - 1 = -(w + 1) by ring, neg_sq, neg_sq]
      exact sub_eq_zero.mp hb

private theorem eta_parameter_nonzero {x w : ℂ} (hx₀ : x ≠ 0) (hx₉ : x - 9 ≠ 0)
    (h₁ : w - 1 ≠ 0) (h₂ : w + 1 ≠ 0) (hx : x = (w ^ 2 - 9) / (w ^ 2 - 1)) :
    w ≠ 0 ∧ w - 3 ≠ 0 ∧ w + 3 ≠ 0 := by
  have hd : w ^ 2 - 1 ≠ 0 := by
    rw [show w ^ 2 - 1 = (w - 1) * (w + 1) by ring]
    exact mul_ne_zero h₁ h₂
  have hn : w ^ 2 - 9 ≠ 0 := by
    intro h
    rw [h, zero_div] at hx
    exact hx₀ hx
  rw [show w ^ 2 - 9 = (w - 3) * (w + 3) by ring] at hn
  refine ⟨?_, left_ne_zero_of_mul hn, right_ne_zero_of_mul hn⟩
  intro he
  rw [he] at hx
  have h : x = 9 := by rw [hx]; norm_num
  exact hx₉ (sub_eq_zero.mpr h)

private theorem sourceEta_parameter {x w : ℂ} (h₁ : w - 1 ≠ 0) (h₂ : w + 1 ≠ 0)
    (hx : x = (w ^ 2 - 9) / (w ^ 2 - 1)) :
    x * (x - 9) ^ 2 / (x - 1) ^ 2 = w ^ 4 * (w - 3) * (w + 3) / ((w - 1) * (w + 1)) := by
  have h : w ^ 2 - 1 = (w - 1) * (w + 1) := by ring
  rw [hx, h]
  field_simp
  ring

private theorem targetEta_parameter {y w : ℂ} (h₁ : w - 1 ≠ 0) (h₂ : w + 1 ≠ 0)
    (hy : y = (w + 3) ^ 2 / (w - 1) ^ 2) :
    y ^ 2 * (y - 9) / (y - 1) =
      -(w * (w - 3) * (w + 3) ^ 4) / ((w - 1) ^ 4 * (w + 1)) := by
  rw [hy]
  have hdiff : (w + 3) ^ 2 / (w - 1) ^ 2 - 1 = 8 * (w + 1) / (w - 1) ^ 2 := by
    field_simp
    ring
  rw [hdiff]
  field_simp
  ring

private noncomputable def diagonal47SourceNumerator (w : ℂ) : ℂ :=
  (w ^ 2 - 3) ^ 3 * (w ^ 6 - 9 * w ^ 4 + 243 * w ^ 2 - 243) ^ 3

private noncomputable def diagonal47TargetNumerator (w : ℂ) : ℂ :=
  -(w ^ 2 - 6 * w - 3) ^ 3 *
    (w ^ 6 + 6 * w ^ 5 + 27 * w ^ 4 - 60 * w ^ 3 - 249 * w ^ 2 - 234 * w - 3) ^ 3

private theorem sourceJ_parameter {w : ℂ} (h₁ : w - 1 ≠ 0) (h₂ : w + 1 ≠ 0)
    (h₀ : w ≠ 0) (hm : w - 3 ≠ 0) (hp : w + 3 ≠ 0) :
    levelThreeSourceJ (w ^ 4 * (w - 3) * (w + 3) / ((w - 1) * (w + 1))) =
      diagonal47SourceNumerator w / (w ^ 12 * (w - 3) ^ 3 * (w - 1) * (w + 1) * (w + 3) ^ 3) := by
  unfold levelThreeSourceJ diagonal47SourceNumerator
  field_simp
  ring

private theorem targetJ_parameter {w : ℂ} (h₁ : w - 1 ≠ 0) (h₂ : w + 1 ≠ 0)
    (h₀ : w ≠ 0) (hm : w - 3 ≠ 0) (hp : w + 3 ≠ 0) :
    levelThreeTargetJ (-(w * (w - 3) * (w + 3) ^ 4) / ((w - 1) ^ 4 * (w + 1))) =
      diagonal47TargetNumerator w / (w * (w - 3) * (w - 1) ^ 12 * (w + 1) ^ 3 * (w + 3) ^ 4) := by
  unfold levelThreeTargetJ diagonal47TargetNumerator
  field_simp
  ring

private theorem levelThreeCoordinate_eq_of_linear {x y : ℂ}
    (hx : x - 1 ≠ 0) (h : (x - 1) * y - (x - 9) = 0) :
    y ^ 2 * (y - 9) / (y - 1) = x * (x - 9) ^ 2 / (x - 1) ^ 2 := by
  have hxy : y = (x - 9) / (x - 1) := (eq_div_iff hx).mpr (by linear_combination h)
  have hy₁ : (x - 9) - 1 * (x - 1) ≠ 0 := by
    rw [show x - 9 - 1 * (x - 1) = -8 by ring]
    norm_num
  rw [hxy]
  field_simp
  ring

private theorem diagonal47_parameter_root (z : ℍ)
    (h : modularJ (scalePoint 12 (by decide) z) = modularJ z)
    (hq : let x := levelSixOrdinaryEta z
          let y := levelSixOrdinaryEta (scalePoint 2 (by decide) z)
          y ^ 2 - (x ^ 2 - 8 * x + 9) * y + x ^ 2 = 0) :
    ∃ w : ℂ, w - 1 ≠ 0 ∧ w + 1 ≠ 0 ∧
      levelSixOrdinaryEta z = (w ^ 2 - 9) / (w ^ 2 - 1) ∧
      (w - 1) ^ 11 * (w + 1) ^ 2 * (w + 3) * diagonal47SourceNumerator w -
        diagonal47TargetNumerator w * w ^ 11 * (w - 3) ^ 2 = 0 := by
  let v := scalePoint 2 (by decide) z
  obtain ⟨w, h₁, h₂, hx, hy⟩ := exists_levelTwelve_parameter
    (sub_ne_zero.mpr (levelSixOrdinaryEta_ne_one z)) hq
  obtain ⟨h₀, hm, hp⟩ := eta_parameter_nonzero (levelSixOrdinaryEta_ne_zero z)
    (levelSixOrdinaryEta_sub_ne_zero z) h₁ h₂ hx
  have hs := (levelThreeCoordinate_eq_source z).trans (sourceEta_parameter h₁ h₂ hx)
  have ht := (levelThreeCoordinate_eq_target v).trans (targetEta_parameter h₁ h₂ hy)
  have hvc : scalePoint 3 (by decide) (scalePoint 2 (by decide) v) =
      scalePoint 12 (by decide) z := by
    apply UpperHalfPlane.ext
    simp only [v, coe_scalePoint, Nat.cast_ofNat]
    ring
  rw [← hvc, modularJ_scaleThree_eq_levelThreeTargetJ, ht, targetJ_parameter h₁ h₂ h₀ hm hp,
    modularJ_eq_levelThreeSourceJ, hs, sourceJ_parameter h₁ h₂ h₀ hm hp] at h
  have hDs : w ^ 12 * (w - 3) ^ 3 * (w - 1) * (w + 1) * (w + 3) ^ 3 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ h₀)
      (pow_ne_zero _ hm)) h₁) h₂) (pow_ne_zero _ hp)
  have hDt : w * (w - 3) * (w - 1) ^ 12 * (w + 1) ^ 3 * (w + 3) ^ 4 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h₀ hm)
      (pow_ne_zero _ h₁)) (pow_ne_zero _ h₂)) (pow_ne_zero _ hp)
  have he := (div_eq_div_iff hDs hDt).mp h.symm
  refine ⟨w, h₁, h₂, hx, ?_⟩
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h₀ hm) h₁) h₂)
    (pow_ne_zero 3 hp))
  linear_combination he

private theorem levelThree_diagonal_j_candidates {j t : ℂ} (ht : t ≠ 0)
    (hS : j = levelThreeSourceJ t) (hT : j = levelThreeTargetJ t) :
    j * (j - 54000) * (j + 32768) * (j - 8000) = 0 := by
  let N := (t + 27) * (t + 243) ^ 3
  let D := t ^ 3
  have hD : D ≠ 0 := pow_ne_zero _ ht
  have hJ : j = N / D := hS
  have h := (div_eq_div_iff hD ht).mp (hS.symm.trans hT)
  change N * t = (t + 27) * (t + 3) ^ 3 * D at h
  have hf : (t + 27) * ((t + 243) ^ 3 - t ^ 2 * (t + 3) ^ 3) = 0 := by
    apply mul_left_cancel₀ ht
    dsimp only [N, D] at h
    linear_combination h
  have hc : N * (N - 54000 * D) * (N + 32768 * D) * (N - 8000 * D) =
      (t + 27) * ((t + 243) ^ 3 - t ^ 2 * (t + 3) ^ 3) *
        (-((t + 243) ^ 3) * (t ^ 2 - 7290 * t + 531441) * (t ^ 2 + 33534 * t + 531441) *
          (t ^ 3 - 53217 * t ^ 2 - 1240029 * t - 14348907)) := by
    dsimp only [N, D]
    ring
  rw [hf, zero_mul] at hc
  rw [hJ]
  apply mul_left_cancel₀ (pow_ne_zero 4 hD)
  rw [mul_zero, ← hc]
  field_simp

private theorem diagonal47_root_linear (z : ℍ)
    (h : modularJ (scalePoint 12 (by decide) z) = modularJ z)
    (hl : let x := levelSixOrdinaryEta z
          let y := levelSixOrdinaryEta (scalePoint 2 (by decide) z)
          (x - 1) * y - (x - 9) = 0) :
    let j := modularJ z
    j * (j - 54000) * (j + 32768) * (j - 8000) = 0 := by
  let v := scalePoint 2 (by decide) z
  have ht := (levelThreeCoordinate_eq_target v).trans
    (levelThreeCoordinate_eq_of_linear (sub_ne_zero.mpr (levelSixOrdinaryEta_ne_one z)) hl)
  rw [← levelThreeCoordinate_eq_source z] at ht
  have hv : scalePoint 3 (by decide) (scalePoint 2 (by decide) v) =
      scalePoint 12 (by decide) z := by
    apply UpperHalfPlane.ext
    simp only [v, coe_scalePoint, Nat.cast_ofNat]
    ring
  rw [← hv, modularJ_scaleThree_eq_levelThreeTargetJ, ht] at h
  exact levelThree_diagonal_j_candidates (levelThreeAnalyticT_ne_zero z)
    (modularJ_eq_levelThreeSourceJ z) h.symm

end NewmanParity
