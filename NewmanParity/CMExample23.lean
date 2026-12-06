module

public import NewmanParity.LevelSixOrientedTraces
public import NewmanParity.LevelThreeJ
import all NewmanParity.LevelSixOrdinaryEta
import all NewmanParity.AnalyticTraceSlash
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# The class polynomials of discriminant minus twenty-three

The orientation-one forms give a level-six cyclic self-isogeny. The two
ends of its classical modular correspondence have the same `j`-value.
-/


public section

open Matrix UpperHalfPlane
open scoped MatrixGroups

namespace NewmanParity

/-- The classical modular invariant at an actual orientation-one form of
 discriminant `-23` is unchanged upon scaling its period by six. -/
theorem modularJ_scaleSix_point_discriminant23 (Q : LevelSixOrientedCMForm 23 1) :
    modularJ (scalePoint 6 (by decide) (Q.val.point (by decide))) =
      modularJ (Q.val.point (by decide)) := by
  let z := Q.val.point (by decide : 0 < 23)
  let R := Q.val.toPositiveCMForm
  have hβ : (R.b : ZMod 12) = ((1 : ℤ) : ZMod 12) := Q.property
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hβ
  change 1 - R.b = 12 * k at hk
  obtain ⟨l, hl⟩ := Q.val.level
  change R.a = 6 * l at hl
  have hd : R.b ^ 2 - 4 * R.a * R.c = -23 := R.disc
  let γ : SL(2, ℤ) := ⟨!![k, -R.c; l, 1 - 6 * k], by
    rw [Matrix.det_fin_two_of]
    apply mul_left_cancel₀ (by decide : (24 : ℤ) ≠ 0)
    have hb : R.b = 1 - 12 * k := by omega
    rw [hl, hb] at hd
    linear_combination -hd⟩
  have hγ : γ • scalePoint 6 (by decide) z = z := by
    apply UpperHalfPlane.ext
    rw [← integralMoebius_coe, integralMoebius]
    apply (div_eq_iff (UpperHalfPlane.denom_ne_zero γ (scalePoint 6 (by decide) z))).mpr
    have hz : (R.a : ℂ) * (z : ℂ) ^ 2 + (R.b : ℂ) * (z : ℂ) + (R.c : ℂ) = 0 :=
      Q.val.point_quadratic (by decide)
    rw [hl, show R.b = 1 - 12 * k by omega] at hz
    simp only [Int.cast_mul, Int.cast_sub, Int.cast_ofNat, Int.cast_one] at hz
    simp only [UpperHalfPlane.num, UpperHalfPlane.denom, coe_scalePoint, Nat.cast_ofNat]
    change (k : ℂ) * (6 * (z : ℂ)) + ((-R.c : ℤ) : ℂ) =
      (z : ℂ) * ((l : ℂ) * (6 * (z : ℂ)) + ((1 - 6 * k : ℤ) : ℂ))
    push_cast
    linear_combination -hz
  calc
    modularJ (scalePoint 6 (by decide) z) = modularJ (γ • scalePoint 6 (by decide) z) :=
      (modularJ_smul γ _).symm
    _ = modularJ z := congrArg modularJ hγ

private noncomputable def sourceNumerator (x : ℂ) : ℂ :=
  let a := x * (x - 9) ^ 2
  let b := (x - 1) ^ 2
  (a + 27 * b) * (a + 243 * b) ^ 3

private noncomputable def sourceDenominator (x : ℂ) : ℂ :=
  (x - 1) ^ 2 * (x * (x - 9) ^ 2) ^ 3

private noncomputable def targetNumerator (x : ℂ) : ℂ :=
  let c := x ^ 2 * (x - 9)
  let d := x - 1
  (c + 27 * d) * (c + 3 * d) ^ 3

private noncomputable def targetDenominator (x : ℂ) : ℂ :=
  (x - 1) ^ 3 * (x ^ 2 * (x - 9))

private noncomputable def starredNumerator (x : ℂ) : ℂ :=
  let a := x * (x - 9)
  let b := x - 1
  a ^ 2 + 4 * a * b + 81 * b ^ 2

private noncomputable def starredDenominator (x : ℂ) : ℂ :=
  x * (x - 9) * (x - 1)

private theorem levelSixOrdinaryEta_sub_ne_zero (z : ℍ) : levelSixOrdinaryEta z - 9 ≠ 0 := by
  intro h
  apply ordinaryEtaTwo_ne_zero z
  rw [ordinaryEtaTwo_eq_ratio, h, zero_div]

private theorem sourceDenominator_ne_zero (z : ℍ) :
    sourceDenominator (levelSixOrdinaryEta z) ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr (levelSixOrdinaryEta_ne_one z)))
    (pow_ne_zero _ (mul_ne_zero (levelSixOrdinaryEta_ne_zero z)
      (pow_ne_zero _ (levelSixOrdinaryEta_sub_ne_zero z))))

private theorem targetDenominator_ne_zero (z : ℍ) :
    targetDenominator (levelSixOrdinaryEta z) ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr (levelSixOrdinaryEta_ne_one z)))
    (mul_ne_zero (pow_ne_zero _ (levelSixOrdinaryEta_ne_zero z))
      (levelSixOrdinaryEta_sub_ne_zero z))

private theorem starredDenominator_ne_zero (z : ℍ) :
    starredDenominator (levelSixOrdinaryEta z) ≠ 0 :=
  mul_ne_zero (mul_ne_zero (levelSixOrdinaryEta_ne_zero z)
    (levelSixOrdinaryEta_sub_ne_zero z)) (sub_ne_zero.mpr (levelSixOrdinaryEta_ne_one z))

private theorem source_eq (z : ℍ) :
    modularJ z = sourceNumerator (levelSixOrdinaryEta z) /
      sourceDenominator (levelSixOrdinaryEta z) := by
  have h := (div_eq_iff (levelSixAnalyticU_ne_zero z)).mp
    (show levelThreeAnalyticT z / levelSixAnalyticU z = _ from ordinaryEtaTwo_eq_ratio z)
  rw [levelSixAnalyticU_eq_ordinaryEta] at h
  rw [modularJ_eq_levelThreeSourceJ, levelThreeSourceJ, h, sourceNumerator, sourceDenominator]
  field_simp [levelSixOrdinaryEta_ne_zero z, levelSixOrdinaryEta_sub_ne_zero z,
    sub_ne_zero.mpr (levelSixOrdinaryEta_ne_one z)]

private theorem target_eq (z : ℍ) :
    modularJ (scalePoint 6 (by decide) z) = targetNumerator (levelSixOrdinaryEta z) /
      targetDenominator (levelSixOrdinaryEta z) := by
  have hz : scalePoint 3 (by decide) (scalePoint 2 (by decide) z) =
      scalePoint 6 (by decide) z := by
    apply UpperHalfPlane.ext
    simp only [coe_scalePoint, Nat.cast_ofNat]
    ring
  have ht : levelThreeAnalyticT (scalePoint 2 (by decide) z) =
      levelThreeAnalyticTDouble z := by
    rw [levelThreeAnalyticT, levelThreeAnalyticTDouble]
    simp only [coe_scalePoint, Nat.cast_ofNat]
    rw [show (3 : ℂ) * (2 * (z : ℂ)) = 6 * (z : ℂ) by ring]
  have hs := (div_eq_iff (levelSixAnalyticU_ne_zero z)).mp
    (show levelThreeAnalyticTDouble z / levelSixAnalyticU z = levelSixOrdinaryEta z from rfl)
  rw [levelSixAnalyticU_eq_ordinaryEta] at hs
  rw [← hz, modularJ_scaleThree_eq_levelThreeTargetJ, ht, levelThreeTargetJ, hs,
    targetNumerator, targetDenominator]
  field_simp [levelSixOrdinaryEta_ne_zero z, levelSixOrdinaryEta_sub_ne_zero z,
    sub_ne_zero.mpr (levelSixOrdinaryEta_ne_one z)]

private theorem starred_eq (z : ℍ) :
    levelSixAnalyticJ z = starredNumerator (levelSixOrdinaryEta z) /
      starredDenominator (levelSixOrdinaryEta z) := by
  rw [levelSixAnalyticJ, levelSixAnalyticU_eq_ordinaryEta, starredNumerator, starredDenominator]
  field_simp [levelSixOrdinaryEta_ne_zero z, levelSixOrdinaryEta_sub_ne_zero z,
    sub_ne_zero.mpr (levelSixOrdinaryEta_ne_one z)]

/-! The following polynomial identities certify the finite algebraic
elimination. Each quotient is checked in the coefficient ring. -/

private noncomputable def factor1 (x : ℂ) : ℂ :=
  x ^ 2 - 18 * x + 9

private noncomputable def factor2 (x : ℂ) : ℂ :=
  x ^ 2 - 2 * x + 9

private noncomputable def factor3 (x : ℂ) : ℂ :=
  x ^ 4 - 20 * x ^ 3 + 182 * x ^ 2 - 180 * x + 81

private noncomputable def factor4 (x : ℂ) : ℂ :=
  x ^ 4 - 9 * x ^ 3 + 72 * x ^ 2 - 81 * x + 81

private noncomputable def factor5 (x : ℂ) : ℂ :=
  x ^ 6 - 32 * x ^ 5 + 316 * x ^ 4 - 439 * x ^ 3 - 306 * x ^ 2 + 243 * x + 729

private theorem diagonal_identity (x : ℂ) :
    sourceNumerator x * targetDenominator x - targetNumerator x * sourceDenominator x =
      (-(x ^ 2 * (x - 9) * (x - 1) ^ 2)) *
        (factor1 x * (factor2 x * (factor3 x * (factor4 x * factor5 x)))) := by
  unfold sourceNumerator targetNumerator sourceDenominator targetDenominator
    factor1 factor2 factor3 factor4 factor5
  ring

private theorem certificate1 (x : ℂ) :
    (sourceNumerator x) ^ 2 - 4834944 * (sourceNumerator x) * (sourceDenominator x)
      + 14670139392 * (sourceDenominator x) ^ 2 =
      factor1 x * (
        (x ^ 4 - 180 * x ^ 3 + 1206 * x ^ 2 - 1620 * x + 81) *
        (x ^ 6 - 2214 * x ^ 5 + 26487 * x ^ 4 - 107892 * x ^ 3 + 63423 * x ^ 2 - 39366 * x
          + 59049) *
        (x ^ 12 - 4831164 * x ^ 11 - 18660942 * x ^ 10 + 381963924 * x ^ 9 + 13483460799 * x ^ 8
          - 291349498104 * x ^ 7 + 1022129450748 * x ^ 6 - 2645976714552 * x ^ 5
          + 4484239105167 * x ^ 4 - 3650878501452 * x ^ 3 + 1013233718898 * x ^ 2 + 51139504548 * x
          + 3486784401)) := by
  unfold sourceNumerator sourceDenominator factor1
  ring

private theorem root_of_factor1 {x j : ℂ} (hj : j = sourceNumerator x / sourceDenominator x)
    (hb : sourceDenominator x ≠ 0) (hf : factor1 x = 0) :
    j ^ 2 - 4834944 * j + 14670139392 = 0 := by
  have h := certificate1 x
  rw [hf, zero_mul] at h
  rw [hj]
  apply (mul_left_cancel₀ (pow_ne_zero 2 hb))
  rw [mul_zero, ← h]
  field_simp

private theorem certificate2 (x : ℂ) :
    (sourceNumerator x) - 8000 * (sourceDenominator x) =
      factor2 x * (
        (x ^ 2 - 90 * x + 81) *
        (x ^ 4 - 7236 * x ^ 3 + 26406 * x ^ 2 - 26244 * x + 6561) *
        (x ^ 4 + 12 * x ^ 3 + 310 * x ^ 2 + 108 * x + 81)) := by
  unfold sourceNumerator sourceDenominator factor2
  ring

private theorem root_of_factor2 {x j : ℂ} (hj : j = sourceNumerator x / sourceDenominator x)
    (hb : sourceDenominator x ≠ 0) (hf : factor2 x = 0) :
    j - 8000 = 0 := by
  have h := certificate2 x
  rw [hf, zero_mul] at h
  rw [hj]
  apply (mul_left_cancel₀ (pow_ne_zero 1 hb))
  rw [mul_zero, ← h]
  field_simp

private theorem certificate3 (x : ℂ) :
    (sourceNumerator x) ^ 2 - 1264000 * (sourceNumerator x) * (sourceDenominator x)
      - 681472000 * (sourceDenominator x) ^ 2 =
      factor3 x * (
        (x ^ 4 + 1116 * x ^ 3 - 4698 * x ^ 2 - 2916 * x + 6561) *
        (x ^ 8 - 1263816 * x ^ 7 + 21795804 * x ^ 6 + 95603976 * x ^ 5 + 124750854 * x ^ 4
          - 1144605816 * x ^ 3 + 1511418204 * x ^ 2 - 650483784 * x + 43046721) *
        (x ^ 8 + 88 * x ^ 7 + 10108 * x ^ 6 - 131160 * x ^ 5 + 674086 * x ^ 4 - 1180440 * x ^ 3
          + 818748 * x ^ 2 + 64152 * x + 6561)) := by
  unfold sourceNumerator sourceDenominator factor3
  ring

private theorem root_of_factor3 {x j : ℂ} (hj : j = sourceNumerator x / sourceDenominator x)
    (hb : sourceDenominator x ≠ 0) (hf : factor3 x = 0) :
    j ^ 2 - 1264000 * j - 681472000 = 0 := by
  have h := certificate3 x
  rw [hf, zero_mul] at h
  rw [hj]
  apply (mul_left_cancel₀ (pow_ne_zero 2 hb))
  rw [mul_zero, ← h]
  field_simp

private theorem certificate4 (x : ℂ) :
    (sourceNumerator x) ^ 2 + 191025 * (sourceNumerator x) * (sourceDenominator x)
      - 121287375 * (sourceDenominator x) ^ 2 =
      factor4 x * (
        (x ^ 2 + 54 * x + 9) *
        (x ^ 6 + 192402 * x ^ 5 + 998487 * x ^ 4 - 3688740 * x ^ 3 + 3212703 * x ^ 2 - 511758 * x
          + 59049) *
        (x ^ 12 - 54 * x ^ 11 + 193671 * x ^ 10 - 8863182 * x ^ 9 + 172871415 * x ^ 8
          - 1032786693 * x ^ 7 + 2332435500 * x ^ 6 - 1353580227 * x ^ 5 + 3419822835 * x ^ 4
          - 16056426933 * x ^ 3 + 24149210481 * x ^ 2 - 15109399071 * x + 3486784401)) := by
  unfold sourceNumerator sourceDenominator factor4
  ring

private theorem root_of_factor4 {x j : ℂ} (hj : j = sourceNumerator x / sourceDenominator x)
    (hb : sourceDenominator x ≠ 0) (hf : factor4 x = 0) :
    j ^ 2 + 191025 * j - 121287375 = 0 := by
  have h := certificate4 x
  rw [hf, zero_mul] at h
  rw [hj]
  apply (mul_left_cancel₀ (pow_ne_zero 2 hb))
  rw [mul_zero, ← h]
  field_simp

private theorem certificate5 (x : ℂ) :
    (sourceNumerator x) ^ 3 + 3491750 * (sourceNumerator x) ^ 2 * (sourceDenominator x)
      - 5151296875 * (sourceNumerator x) * (sourceDenominator x) ^ 2
      + 12771880859375 * (sourceDenominator x) ^ 3 =
      factor5 x * (
        (x ^ 6 - 158 * x ^ 5 + 23367 * x ^ 4 + 40700 * x ^ 3 + 210303 * x ^ 2 - 12798 * x + 729) *
        (x ^ 6 + 3 * x ^ 5 - 34 * x ^ 4 - 439 * x ^ 3 + 2844 * x ^ 2 - 2592 * x + 729) *
        (x ^ 6 + 3493962 * x ^ 5 - 12730689 * x ^ 4 + 25179660 * x ^ 3 - 23416209 * x ^ 2
          + 7203978 * x + 531441) *
        (x ^ 12 + 27 * x ^ 11 + 3494502 * x ^ 10 + 122259861 * x ^ 9 + 2824772940 * x ^ 8
          - 79461294516 * x ^ 7 + 752851543743 * x ^ 6 - 2606555484054 * x ^ 5
          + 4568548499730 * x ^ 4 - 4733890955091 * x ^ 3 + 3162513451707 * x ^ 2
          - 1349385563187 * x + 282429536481)) := by
  unfold sourceNumerator sourceDenominator factor5
  ring

private theorem root_of_factor5 {x j : ℂ} (hj : j = sourceNumerator x / sourceDenominator x)
    (hb : sourceDenominator x ≠ 0) (hf : factor5 x = 0) :
    j ^ 3 + 3491750 * j ^ 2 - 5151296875 * j + 12771880859375 = 0 := by
  have h := certificate5 x
  rw [hf, zero_mul] at h
  rw [hj]
  apply (mul_left_cancel₀ (pow_ne_zero 3 hb))
  rw [mul_zero, ← h]
  field_simp

private theorem certificate6 (x : ℂ) :
    (starredNumerator x) ^ 3 + 13 * (starredNumerator x) ^ 2 * (starredDenominator x)
      - 274 * (starredNumerator x) * (starredDenominator x) ^ 2
      - 4265 * (starredDenominator x) ^ 3 =
      factor5 x * (
        (x ^ 6 + 3 * x ^ 5 - 34 * x ^ 4 - 439 * x ^ 3 + 2844 * x ^ 2 - 2592 * x + 729)) := by
  unfold starredNumerator starredDenominator factor5
  ring

private theorem root_of_factor6 {x j : ℂ} (hj : j = starredNumerator x / starredDenominator x)
    (hb : starredDenominator x ≠ 0) (hf : factor5 x = 0) :
    j ^ 3 + 13 * j ^ 2 - 274 * j - 4265 = 0 := by
  have h := certificate6 x
  rw [hf, zero_mul] at h
  rw [hj]
  apply (mul_left_cancel₀ (pow_ne_zero 3 hb))
  rw [mul_zero, ← h]
  field_simp

/-- At an actual orientation-one period for `-23`, the diagonal degree-six
correspondence gives four exceptional classical factors and one joint factor
for the classical and extended invariants. -/
theorem cmExample23_root_alternatives (Q : LevelSixOrientedCMForm 23 1) :
    let z := Q.val.point (by decide)
    let j := modularJ z
    let jStar := levelSixAnalyticJ z
    j ^ 2 - 4834944 * j + 14670139392 = 0 ∨
    j - 8000 = 0 ∨
    j ^ 2 - 1264000 * j - 681472000 = 0 ∨
    j ^ 2 + 191025 * j - 121287375 = 0 ∨
    (j ^ 3 + 3491750 * j ^ 2 - 5151296875 * j + 12771880859375 = 0 ∧
      jStar ^ 3 + 13 * jStar ^ 2 - 274 * jStar - 4265 = 0) := by
  let z := Q.val.point (by decide)
  let x := levelSixOrdinaryEta z
  have h := modularJ_scaleSix_point_discriminant23 Q
  change modularJ (scalePoint 6 (by decide) z) = modularJ z at h
  rw [target_eq, source_eq] at h
  have hz := sub_eq_zero.mpr ((div_eq_div_iff (sourceDenominator_ne_zero z)
    (targetDenominator_ne_zero z)).mp h.symm)
  rw [diagonal_identity] at hz
  have hn : -(x ^ 2 * (x - 9) * (x - 1) ^ 2) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (levelSixOrdinaryEta_ne_zero z))
      (levelSixOrdinaryEta_sub_ne_zero z)) (pow_ne_zero _
        (sub_ne_zero.mpr (levelSixOrdinaryEta_ne_one z))))
  rcases (mul_eq_zero.mp hz).resolve_left hn with hf
  simp only [mul_eq_zero] at hf
  rcases hf with h₁ | h₂ | h₃ | h₄ | h₅
  · exact Or.inl (root_of_factor1 (source_eq z) (sourceDenominator_ne_zero z) h₁)
  · exact Or.inr (Or.inl (root_of_factor2 (source_eq z) (sourceDenominator_ne_zero z) h₂))
  · exact Or.inr (Or.inr (Or.inl (root_of_factor3 (source_eq z) (sourceDenominator_ne_zero z) h₃)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      (root_of_factor4 (source_eq z) (sourceDenominator_ne_zero z) h₄))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr
      ⟨root_of_factor5 (source_eq z) (sourceDenominator_ne_zero z) h₅,
        root_of_factor6 (starred_eq z) (starredDenominator_ne_zero z) h₅⟩)))

end NewmanParity
