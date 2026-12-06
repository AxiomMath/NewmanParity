module

public import NewmanParity.EtaCusps
public import NewmanParity.LevelSixOrientations
import Mathlib.Tactic.LinearCombination

/-!
# Exact level-six Hauptmodul value at a ramified CM point

The point of discriminant `-8` represented by `[6,-4,1]` is fixed by `W₂`.
The two level-three coordinates therefore coincide. This computes the
Hauptmodul value without using rounding or asserting any orbit count.
-/

public section

namespace NewmanParity

open UpperHalfPlane

/-- The level-six form `[6,-4,1]` of discriminant `-8`. -/
def levelSixFormEight : LevelSixCMForm 8 :=
  ⟨⟨6, -4, 1, by decide, by decide⟩, by decide⟩

/-- The ramified form `[6,-4,1]` has orientation eight modulo twelve. -/
theorem levelSixFormEight_orientation : levelSixFormEight.orientation = 8 := by
  unfold LevelSixCMForm.orientation levelSixFormEight
  decide

/-- The distinguished root of the ramified form is fixed by `W₂`. -/
theorem atkinLehnerTwo_levelSixFormEight :
    levelSixAtkinLehnerTwo (levelSixFormEight.point (by decide)) =
      levelSixFormEight.point (by decide) := by
  let z := levelSixFormEight.point (by decide)
  change levelSixAtkinLehnerTwo z = z
  have hz : 6 * (z : ℂ) ^ 2 - 4 * (z : ℂ) + 1 = 0 := by
    simpa only [z, levelSixFormEight, Int.cast_ofNat, Int.cast_neg, Int.cast_one, ← sub_eq_add_neg,
      neg_mul] using levelSixFormEight.point_quadratic (by decide)
  apply UpperHalfPlane.ext
  rw [coe_levelSixAtkinLehnerTwo, div_eq_iff]
  · linear_combination -hz
  · intro h
    have hi := congrArg Complex.im h
    norm_num [Complex.sub_im, Complex.mul_im] at hi
    exact (show 0 < z.im from z.coe_im_pos).ne' hi

/-- An exact Hauptmodul evaluation at the discriminant `-8` Atkin–Lehner
fixed point. This is a value, not the projectively weighted trace. -/
theorem levelSixAnalyticJ_levelSixFormEight :
    levelSixAnalyticJ (levelSixFormEight.point (by decide)) = -10 := by
  let z := levelSixFormEight.point (by decide)
  let U := levelSixAnalyticU z
  let t := levelThreeAnalyticT z
  let t₂ := (ModularForm.eta (2 * (z : ℂ)) / ModularForm.eta (6 * (z : ℂ))) ^ 12
  have he : t = t₂ := by
    simpa only [z, t, t₂, atkinLehnerTwo_levelSixFormEight] using
      levelThreeAnalyticT_atkinLehnerTwo z
  have hsum : t + t₂ = U ^ 2 + 9 * U := levelThreeAnalyticT_sum_double z
  have hprod : t * t₂ = U ^ 3 := levelThreeAnalyticT_mul_double z
  have hu : U ≠ 0 := levelSixAnalyticU_ne_zero z
  rw [← he] at hsum hprod
  have hh : U ^ 4 + 14 * U ^ 3 + 81 * U ^ 2 = 0 := by
    have hsq := congrArg (fun w : ℂ ↦ w ^ 2) hsum
    linear_combination -hsq + 4 * hprod
  have hp : U ^ 2 + 14 * U + 81 = 0 := by
    apply (mul_eq_zero.mp (show U ^ 2 * (U ^ 2 + 14 * U + 81) = 0 by
      linear_combination hh)).resolve_left (pow_ne_zero _ hu)
  change U + 4 + 81 / U = -10
  field_simp [hu]
  linear_combination hp

end NewmanParity
