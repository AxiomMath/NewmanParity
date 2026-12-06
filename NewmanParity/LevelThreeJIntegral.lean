module

public import NewmanParity.LevelThreeJ
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree

/-!
# Integrality via the actual level-three `j`-map

The source formula gives a monic equation over the ring of algebraic integers.
The target formula, through the Fricke involution, also controls the reciprocal.
-/

public section

open Polynomial UpperHalfPlane

namespace NewmanParity

/-- Integrality of the classical `j` implies integrality of the actual eta coordinate. -/
theorem isIntegral_levelThreeAnalyticT {z : ℍ} (hj : IsIntegral ℤ (modularJ z)) :
    IsIntegral ℤ (levelThreeAnalyticT z) := by
  let S := integralClosure ℤ ℂ
  let J : S := ⟨modularJ z, hj⟩
  let P : S[X] := (X + C 27) * (X + C 243) ^ 3 - C J * X ^ 3
  have hp : P.Monic := by
    have h₁ : IsMonicOfDegree (X + C (27 : S)) 1 :=
      ⟨natDegree_X_add_C _, monic_X_add_C _⟩
    have h₂ : IsMonicOfDegree (X + C (243 : S)) 1 :=
      ⟨natDegree_X_add_C _, monic_X_add_C _⟩
    have hm := h₁.mul (h₂.pow 3)
    dsimp only [P]
    apply (hm.sub ?_).monic
    have hdeg : (C J * X ^ 3).natDegree ≤ (C J).natDegree + (X ^ 3 : S[X]).natDegree :=
      natDegree_mul_le
    simpa using hdeg.trans_lt (by simp)
  have hroot : aeval (levelThreeAnalyticT z) P = 0 := by
    have h := modularJ_eq_levelThreeSourceJ z
    unfold levelThreeSourceJ at h
    have ht := pow_ne_zero 3 (levelThreeAnalyticT_ne_zero z)
    have he := (eq_div_iff ht).mp h
    have hJ : algebraMap S ℂ J = modularJ z := rfl
    simp only [P, map_sub, map_mul, map_add, map_pow, aeval_X, aeval_C, hJ, map_ofNat]
    exact sub_eq_zero.mpr he.symm
  exact isIntegral_trans (R := ℤ) (A := S) _ ⟨P, hp, hroot⟩

/-- Integrality of the classical `j` of the quotient controls the Fricke reciprocal. -/
theorem isIntegral_levelThreeAnalyticT_reciprocal {z : ℍ}
    (hj : IsIntegral ℤ (modularJ (scalePoint 3 (by decide) z))) :
    IsIntegral ℤ ((3 : ℂ) ^ 6 / levelThreeAnalyticT z) := by
  rw [← levelThreeAnalyticT_fricke]
  apply isIntegral_levelThreeAnalyticT
  rwa [levelThreeFricke, modularJ_smul]

/-- The second degeneracy map evaluates the level-three coordinate at `2z`. -/
theorem levelThreeAnalyticT_scalePoint_two (z : ℍ) :
    levelThreeAnalyticT (scalePoint 2 (by decide) z) =
      (ModularForm.eta (2 * (z : ℂ)) / ModularForm.eta (6 * (z : ℂ))) ^ 12 := by
  simp only [levelThreeAnalyticT, coe_scalePoint, Nat.cast_ofNat,
    ← mul_assoc, show (3 : ℂ) * 2 = 6 by norm_num]

/-- The product of the actual degeneracy pullbacks is the cube of `U`. -/
theorem levelThreeAnalyticT_mul_scalePoint_two (z : ℍ) :
    levelThreeAnalyticT z * levelThreeAnalyticT (scalePoint 2 (by decide) z) =
      levelSixAnalyticU z ^ 3 := by
  rw [levelThreeAnalyticT_scalePoint_two]
  exact levelThreeAnalyticT_mul_double z

/-- The sum of the actual degeneracy pullbacks is `U² + 9U`. -/
theorem levelThreeAnalyticT_add_scalePoint_two (z : ℍ) :
    levelThreeAnalyticT z + levelThreeAnalyticT (scalePoint 2 (by decide) z) =
      levelSixAnalyticU z ^ 2 + 9 * levelSixAnalyticU z := by
  rw [levelThreeAnalyticT_scalePoint_two]
  exact levelThreeAnalyticT_sum_double z

/-- The actual level-six invariant is a symmetric rational function of the two actual
level-three pullbacks. This expression does not require choosing a cube root. -/
theorem levelSixAnalyticJ_eq_levelThree_ratios (z : ℍ) :
    levelSixAnalyticJ z =
      levelThreeAnalyticT z / levelThreeAnalyticT (scalePoint 2 (by decide) z) +
      levelThreeAnalyticT (scalePoint 2 (by decide) z) / levelThreeAnalyticT z - 12 := by
  let t := levelThreeAnalyticT z
  let s := levelThreeAnalyticT (scalePoint 2 (by decide) z)
  let u := levelSixAnalyticU z
  have hsum : t + s = u ^ 2 + 9 * u := levelThreeAnalyticT_add_scalePoint_two z
  have hprod : t * s = u ^ 3 := levelThreeAnalyticT_mul_scalePoint_two z
  have ht : t ≠ 0 := levelThreeAnalyticT_ne_zero z
  have hn : s ≠ 0 := levelThreeAnalyticT_ne_zero _
  have hu : u ≠ 0 := levelSixAnalyticU_ne_zero z
  change u + 4 + 81 / u = t / s + s / t - 12
  calc
    _ = (u ^ 2 + 9 * u) ^ 2 / (u ^ 3) - 14 := by field_simp [hu]; ring
    _ = (t + s) ^ 2 / (t * s) - 14 := by rw [hsum, hprod]
    _ = _ := by field_simp [ht, hn]; ring

end NewmanParity
