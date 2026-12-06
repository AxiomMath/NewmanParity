import NewmanParity.CMIntegrality
import NewmanParity.LevelSixCMDegeneracy
import NewmanParity.LevelThreeJIntegral
import Mathlib.Tactic.FieldSimp

/-!
# Integrality of the individual level-six CM values

The four period ratios `τ`, `2τ`, `3τ` and `6τ` come from positive forms
with the same discriminant. Thus the two eta coordinates and their Fricke
reciprocals are algebraic integers. This proves integrality of the individual
values of `U`, `81/U`, and `J`; invariance of the class product under Galois
conjugation is a separate issue.
-/

open UpperHalfPlane

namespace NewmanParity

/-- A classical singular modulus written using a positive form is integral. -/
theorem PositiveCMForm.isIntegral_modularJ {D : ℕ} (Q : PositiveCMForm D) (hd : 0 < D)
    (hD : D % 24 = 23) (hsq : Squarefree D) :
    IsIntegral ℤ (modularJ (Q.point hd)) := by
  unfold modularJ
  rw [← Q.cmClassJ_idealClass hd hD hsq]
  exact cmClassJ_isIntegral D hD hsq _

/-- Positive integral rescaling by a divisor of the leading coefficient
preserves the discriminant and hence the integrality of the singular modulus. -/
theorem PositiveCMForm.isIntegral_modularJ_scalePoint {D : ℕ} (Q : PositiveCMForm D)
    (hd : 0 < D) (hD : D % 24 = 23) (hsq : Squarefree D) (n : ℕ) (hn : 0 < n)
    (hdiv : (n : ℤ) ∣ Q.a) : IsIntegral ℤ (modularJ (scalePoint n hn (Q.point hd))) := by
  have hz : (Q.scalePeriods n (by exact_mod_cast hn) hdiv).point hd =
      scalePoint n hn (Q.point hd) := by
    apply UpperHalfPlane.ext
    simpa only [coe_scalePoint, Int.cast_natCast] using
      Q.point_scalePeriods hd n (by exact_mod_cast hn) hdiv
  rw [← hz]
  exact (Q.scalePeriods n (by exact_mod_cast hn) hdiv).isIntegral_modularJ hd hD hsq

/-- Both selected level-three eta coordinates at an actual level-six CM point
are algebraic integers, along with their Fricke reciprocals `3^6/t`. -/
theorem LevelSixCMForm.isIntegral_levelThree_values {D : ℕ} (Q : LevelSixCMForm D)
    (hd : 0 < D) (hD : D % 24 = 23) (hsq : Squarefree D) :
    let t₁ := levelThreeAnalyticT (Q.point hd)
    let t₂ := levelThreeAnalyticT (scalePoint 2 (by decide) (Q.point hd))
    IsIntegral ℤ t₁ ∧ IsIntegral ℤ t₂ ∧ IsIntegral ℤ ((3 : ℂ) ^ 6 / t₁) ∧
      IsIntegral ℤ ((3 : ℂ) ^ 6 / t₂) := by
  let R := Q.toPositiveCMForm
  let z := Q.point hd
  have hz : R.point hd = z := (Q.point_toPositiveCMForm hd).symm
  have hJ₁ : IsIntegral ℤ (modularJ z) := hz ▸ R.isIntegral_modularJ hd hD hsq
  have hJ (n : ℕ) (hn : 0 < n) (hn6 : (n : ℤ) ∣ 6) :
      IsIntegral ℤ (modularJ (scalePoint n hn z)) := by
    rw [← hz]
    exact R.isIntegral_modularJ_scalePoint hd hD hsq n hn (hn6.trans Q.level)
  have ht : scalePoint 3 (by decide) (scalePoint 2 (by decide) z) =
      scalePoint 6 (by decide) z := by
    apply UpperHalfPlane.ext
    simp only [coe_scalePoint, Nat.cast_ofNat, ← mul_assoc,
      show (3 : ℂ) * 2 = 6 by norm_num]
  refine ⟨isIntegral_levelThreeAnalyticT hJ₁,
    isIntegral_levelThreeAnalyticT (hJ 2 (by decide) (by decide)),
    isIntegral_levelThreeAnalyticT_reciprocal (hJ 3 (by decide) (by decide)),
    isIntegral_levelThreeAnalyticT_reciprocal ?_⟩
  rw [ht]
  exact hJ 6 (by decide) dvd_rfl

/-- The actual eta quotient `U` and its Atkin–Lehner partner `81/U`
are algebraic integers at every indicated level-six CM point. -/
theorem LevelSixCMForm.isIntegral_levelSix_U_and_reciprocal {D : ℕ} (Q : LevelSixCMForm D)
    (hd : 0 < D) (hD : D % 24 = 23) (hsq : Squarefree D) :
    IsIntegral ℤ (levelSixAnalyticU (Q.point hd)) ∧
      IsIntegral ℤ ((81 : ℂ) / levelSixAnalyticU (Q.point hd)) := by
  let z := Q.point hd
  let t := levelThreeAnalyticT z
  let s := levelThreeAnalyticT (scalePoint 2 (by decide) z)
  let u := levelSixAnalyticU z
  have hprod : t * s = u ^ 3 := levelThreeAnalyticT_mul_scalePoint_two z
  obtain ⟨ht, hs, ht', hs'⟩ := Q.isIntegral_levelThree_values hd hD hsq
  refine ⟨IsIntegral.of_pow (by decide : 0 < 3) (hprod ▸ ht.mul hs), ?_⟩
  have hrec : ((3 : ℂ) ^ 6 / t) * (3 ^ 6 / s) = ((81 : ℂ) / u) ^ 3 := by
    rw [div_pow, div_mul_div_comm, hprod, ← pow_add,
      show (6 + 6 : ℕ) = 4 * 3 by decide, pow_mul,
      show (3 : ℂ) ^ 4 = 81 by norm_num]
  exact IsIntegral.of_pow (by decide : 0 < 3) (hrec ▸ ht'.mul hs')

/-- Each individual value in the level-six CM class product is an algebraic integer. -/
theorem LevelSixCMForm.isIntegral_levelSixAnalyticJ {D : ℕ} (Q : LevelSixCMForm D)
    (hd : 0 < D) (hD : D % 24 = 23) (hsq : Squarefree D) :
    IsIntegral ℤ (levelSixAnalyticJ (Q.point hd)) := by
  obtain ⟨hU, hU'⟩ := Q.isIntegral_levelSix_U_and_reciprocal hd hD hsq
  unfold levelSixAnalyticJ
  exact (hU.add (isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := 4))).add hU'

end NewmanParity
