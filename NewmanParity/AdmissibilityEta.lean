module

public import NewmanParity.ThetaProduct

/-!
# The eta expression for admissibility

The binary theta product identifies the unique zero-constant-coefficient
solution of the admissibility Artin–Schreier equation.
-/

public section

open scoped LaurentSeries

namespace NewmanParity

private theorem constantCoeff_triangularTheta : triangularTheta.constantCoeff = 1 := by
  rw [← etaProduct_cube_zmod_two, map_pow, constantCoeff_etaProduct, one_pow]

private theorem constantCoeff_expand_three_triangularTheta :
    (triangularTheta.expand 3 (by decide)).constantCoeff = 1 := by
  rw [PowerSeries.constantCoeff_expand, constantCoeff_triangularTheta]

private theorem X_mul_levelThreeT_mul_expand_triangularTheta_pow_four :
    ((PowerSeries.X : PowerSeries (ZMod 2)) : LaurentSeries (ZMod 2)) *
      levelThreeT (ZMod 2) *
      (((triangularTheta.expand 3 (by decide)) ^ 4 : PowerSeries (ZMod 2)) :
        LaurentSeries (ZMod 2)) = ((triangularTheta ^ 4 : PowerSeries (ZMod 2)) :
          LaurentSeries (ZMod 2)) := by
  let a := etaProduct (ZMod 2)
  let b := a.expand 3 (by decide)
  have hb : b.constantCoeff = 1 := by simp [b, a]
  have hthree : triangularTheta.expand 3 (by decide) = b ^ 3 := by
    rw [← etaProduct_cube_zmod_two, map_pow]
  have hpow : (etaRatio (ZMod 2)) ^ 12 * (b ^ 3) ^ 4 = (a ^ 3) ^ 4 := by
    change (a * b.invOfUnit 1) ^ 12 * (b ^ 3) ^ 4 = (a ^ 3) ^ 4
    rw [← pow_mul, ← pow_mul]
    change _ * b ^ 12 = a ^ 12
    rw [← mul_pow, mul_assoc, PowerSeries.invOfUnit_mul b 1 (by simpa using hb), mul_one]
  rw [levelThreeT, PowerSeries.coe_X, ← mul_assoc, HahnSeries.single_mul_single]
  simp only [show (1 + -1 : ℤ) = 0 by decide, mul_one, HahnSeries.single_zero_one, one_mul]
  rw [← PowerSeries.coe_mul, hthree, hpow, ← etaProduct_cube_zmod_two]

private theorem admissibilitySeries_eq_theta_quotient :
    admissibilitySeries = PowerSeries.X * (triangularTheta.expand 3 (by decide)) ^ 4 *
      (triangularTheta * triangularTheta.expand 3 (by decide)).invOfUnit 1 := by
  let q : PowerSeries (ZMod 2) := PowerSeries.X
  let A := triangularTheta
  let B := A.expand 3 (by decide)
  let C := A * B
  let g := q * B ^ 4 * C.invOfUnit 1
  have hC : C.constantCoeff = 1 := by
    rw [show C = A * B from rfl, map_mul, constantCoeff_triangularTheta,
      constantCoeff_expand_three_triangularTheta, one_mul]
  have hCne : C ≠ 0 := by
    intro he
    rw [he, map_zero] at hC
    exact zero_ne_one hC
  have hprod : C = A ^ 4 + q * B ^ 4 := triangularTheta_mul_expand_three
  have hgC : g * C = q * B ^ 4 := by
    change (q * B ^ 4 * C.invOfUnit 1) * C = _
    rw [mul_assoc, PowerSeries.invOfUnit_mul C 1 (by simpa using hC), mul_one]
  have hg0 : g.coeff 0 = 0 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [g, q]
  have hpow (f : PowerSeries (ZMod 2)) : f ^ 2 = f.expand 2 (by decide) := by
    have hf : frobenius (ZMod 2) 2 = RingHom.id _ := by
      ext a
      exact (by decide : ∀ x : ZMod 2, x ^ 2 = x) a
    rw [← PowerSeries.map_frobenius_expand 2 (by decide), hf]
    exact (congrFun PowerSeries.map_id _).symm
  have hC2 : C ^ 2 = A ^ 8 + q ^ 2 * B ^ 8 := by
    rw [hprod, hpow, map_add, ← hpow, ← hpow, mul_pow, ← pow_mul, ← pow_mul]
  have hgAS : g ^ 2 + g = q * C ^ 2 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hCne)
    calc
      (g ^ 2 + g) * C ^ 2 = (g * C) ^ 2 + (g * C) * C := by ring
      _ = (q * B ^ 4) ^ 2 + (q * B ^ 4) * C := by rw [hgC]
      _ = (q * B ^ 4) * (q * B ^ 4 + C) := by ring
      _ = (q * B ^ 4) * A ^ 4 := by
        congr 1
        rw [hprod]
        have hz : q * B ^ 4 + q * B ^ 4 = 0 := by
          ext n
          rw [map_add, CharTwo.add_self_eq_zero, map_zero]
        calc
          _ = A ^ 4 + (q * B ^ 4 + q * B ^ 4) := by ac_rfl
          _ = A ^ 4 := by rw [hz, add_zero]
      _ = (q * C ^ 2) * C ^ 2 := by dsimp [C]; ring
  have htheta : oddSquareTheta = q * A ^ 8 := by
    rw [oddSquareTheta_eq_X_mul_etaProduct_pow_twentyfour,
      show (24 : ℕ) = 3 * 8 by decide, pow_mul, etaProduct_cube_zmod_two]
  have htheta3 : dilate 3 oddSquareTheta = q ^ 3 * B ^ 8 := by
    rw [htheta, dilate_eq_expand (d := 3) (by decide), map_mul, map_pow,
      PowerSeries.expand_X]
  change admissibilitySeries = g
  apply eq_of_pow_two_add_eq_of_coeff_zero (by simp [coeff_admissibilitySeries_eq_card]) hg0
  rw [admissibilitySeries_artin_schreier, hgAS, hC2, htheta3, htheta]
  ring

/-- At the cusp, the admissibility series is the reciprocal of `1 + t`
in characteristic two. -/
theorem admissibilitySeries_eq_inv_one_add_levelThreeT :
    (admissibilitySeries : LaurentSeries (ZMod 2)) = (1 + levelThreeT (ZMod 2))⁻¹ := by
  let q : PowerSeries (ZMod 2) := PowerSeries.X
  let A := triangularTheta
  let B := A.expand 3 (by decide)
  let C := A * B
  let g := q * B ^ 4 * C.invOfUnit 1
  have hC : C.constantCoeff = 1 := by
    rw [show C = A * B from rfl, map_mul, constantCoeff_triangularTheta,
      constantCoeff_expand_three_triangularTheta, one_mul]
  have hCne : C ≠ 0 := by
    intro he
    rw [he, map_zero] at hC
    exact zero_ne_one hC
  have hgC : g * C = q * B ^ 4 := by
    change (q * B ^ 4 * C.invOfUnit 1) * C = _
    rw [mul_assoc, PowerSeries.invOfUnit_mul C 1 (by simpa using hC), mul_one]
  rw [admissibilitySeries_eq_theta_quotient]
  change (g : LaurentSeries (ZMod 2)) = _
  apply eq_inv_of_mul_eq_one_right
  apply mul_right_cancel₀ (show (C : LaurentSeries (ZMod 2)) ≠ 0 by
    intro hz
    apply hCne
    exact HahnSeries.ofPowerSeries_injective (hz.trans PowerSeries.coe_zero.symm))
  rw [mul_assoc, ← PowerSeries.coe_mul, hgC, one_mul, add_mul, one_mul,
    PowerSeries.coe_mul, PowerSeries.coe_pow]
  rw [mul_left_comm (levelThreeT _) _, ← mul_assoc]
  have h := X_mul_levelThreeT_mul_expand_triangularTheta_pow_four
  rw [PowerSeries.coe_pow] at h
  rw [h, ← PowerSeries.coe_pow, ← PowerSeries.coe_mul,
    add_comm, ← PowerSeries.coe_add]
  exact congrArg (fun a : PowerSeries (ZMod 2) => (a : LaurentSeries (ZMod 2)))
    triangularTheta_mul_expand_three.symm

/-- At the binary cusp the two odd-square theta expansions agree with the
reciprocals of the two rational expressions for the level-one `j`-coordinates.
This is an identity of formal expansions, not an identification of the moduli
maps away from the cusp. -/
theorem oddSquareTheta_levelThreeT_identities :
    (oddSquareTheta : LaurentSeries (ZMod 2)) =
        levelThreeT (ZMod 2) ^ 3 / (1 + levelThreeT (ZMod 2)) ^ 4 ∧
    (dilate 3 oddSquareTheta : LaurentSeries (ZMod 2)) =
        levelThreeT (ZMod 2) / (1 + levelThreeT (ZMod 2)) ^ 4 := by
  let F := HahnSeries.ofPowerSeries ℤ (ZMod 2)
  let Q : PowerSeries (ZMod 2) := PowerSeries.X
  let A := triangularTheta
  let B := A.expand 3 (by decide)
  let C := A * B
  let q := F Q
  let a := F A
  let b := F B
  let c := F C
  let e := F admissibilitySeries
  let t := levelThreeT (ZMod 2)
  have hC : C.constantCoeff = 1 := by
    rw [show C = A * B from rfl, map_mul, constantCoeff_triangularTheta,
      constantCoeff_expand_three_triangularTheta, one_mul]
  have hc : c = a * b := map_mul F A B
  have hcne : c ≠ 0 := by
    intro h
    have h0 : C = 0 := HahnSeries.ofPowerSeries_injective (h.trans (map_zero F).symm)
    rw [h0, map_zero] at hC
    exact zero_ne_one hC
  have hT : q * t * b ^ 4 = a ^ 4 := by
    simpa only [PowerSeries.coe_pow] using
      X_mul_levelThreeT_mul_expand_triangularTheta_pow_four
  have hEC : e * c = q * b ^ 4 := by
    have h : admissibilitySeries * C = Q * B ^ 4 := by
      rw [admissibilitySeries_eq_theta_quotient]
      change (Q * B ^ 4 * C.invOfUnit 1) * C = _
      rw [mul_assoc, PowerSeries.invOfUnit_mul C 1 (by simpa using hC), mul_one]
    simpa only [map_mul, map_pow] using congrArg F h
  have hE : e = (1 + t)⁻¹ := admissibilitySeries_eq_inv_one_add_levelThreeT
  have htheta : oddSquareTheta = Q * A ^ 8 := by
    rw [oddSquareTheta_eq_X_mul_etaProduct_pow_twentyfour,
      show (24 : ℕ) = 3 * 8 by decide, pow_mul, etaProduct_cube_zmod_two]
  have htheta3 : dilate 3 oddSquareTheta = Q ^ 3 * B ^ 8 := by
    rw [htheta, dilate_eq_expand (d := 3) (by decide), map_mul, map_pow,
      PowerSeries.expand_X]
  have hθ : (oddSquareTheta : LaurentSeries (ZMod 2)) = q * a ^ 8 := by
    simpa only [map_mul, map_pow] using congrArg F htheta
  have hθ₃ : (dilate 3 oddSquareTheta : LaurentSeries (ZMod 2)) = q ^ 3 * b ^ 8 := by
    simpa only [map_mul, map_pow] using congrArg F htheta3
  change _ = t ^ 3 / (1 + t) ^ 4 ∧ _ = t / (1 + t) ^ 4
  constructor
  · rw [hθ, div_eq_mul_inv, ← inv_pow, ← hE]
    apply mul_right_cancel₀ (pow_ne_zero 4 hcne)
    symm
    calc
      t ^ 3 * e ^ 4 * c ^ 4 = t ^ 3 * (e * c) ^ 4 := by ring
      _ = t ^ 3 * (q * b ^ 4) ^ 4 := by rw [hEC]
      _ = q * b ^ 4 * (q * t * b ^ 4) ^ 3 := by ring
      _ = q * a ^ 8 * c ^ 4 := by rw [hT, hc]; ring
  · rw [hθ₃, div_eq_mul_inv, ← inv_pow, ← hE]
    apply mul_right_cancel₀ (pow_ne_zero 4 hcne)
    symm
    calc
      t * e ^ 4 * c ^ 4 = t * (e * c) ^ 4 := by ring
      _ = t * (q * b ^ 4) ^ 4 := by rw [hEC]
      _ = q ^ 3 * b ^ 12 * (q * t * b ^ 4) := by ring
      _ = q ^ 3 * b ^ 8 * c ^ 4 := by rw [hT, hc]; ring

end NewmanParity
