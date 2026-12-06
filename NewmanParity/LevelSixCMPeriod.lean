module

public import NewmanParity.CMPeriodHomothety
public import NewmanParity.LevelSixOrientations

/-!
# The orientation condition on changes of CM periods

The scalar by which the embedded order generator acts on the level-six
direction is `m = (b+1)/2` modulo six. The other direction has scalar `1-m`,
and the difference `b` is a unit modulo six.
-/

public section

open scoped MatrixGroups

namespace NewmanParity

/-- The multiplier of the order generator on the level-six direction is
determined by the orientation of the form. -/
theorem LevelSixCMForm.orderConstant_modSix_eq_of_orientation {D : ℕ}
    (hD : D % 24 = 23) (Q R : LevelSixCMForm D) (h : Q.orientation = R.orientation) :
    (Q.toPositiveCMForm.orderConstant : ZMod 6) = (R.toPositiveCMForm.orderConstant : ZMod 6) := by
  change (Q.b : ZMod 12) = (R.b : ZMod 12) at h
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h
  apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr
  refine ⟨k, ?_⟩
  change R.toPositiveCMForm.b - Q.toPositiveCMForm.b = 12 * k at hk
  change R.toPositiveCMForm.orderConstant - Q.toPositiveCMForm.orderConstant = 6 * k
  have hQ := Q.toPositiveCMForm.two_mul_orderConstant hD
  have hR := R.toPositiveCMForm.two_mul_orderConstant hD
  omega

/-- If an integral modular matrix relates two level-six CM points of the same
orientation, its lower left entry is divisible by six. -/
theorem LevelSixCMForm.mem_gamma0_of_smul_eq_of_orientation {D : ℕ}
    (hd : 0 < D) (hD : D % 24 = 23) (Q R : LevelSixCMForm D) (g : SL(2, ℤ))
    (hg : g • Q.point hd = R.point hd) (h : Q.orientation = R.orientation) :
    g ∈ CongruenceSubgroup.Gamma0 6 := by
  let z : UpperHalfPlane := Q.point hd
  let w : UpperHalfPlane := R.point hd
  let a : ℤ := g 0 0
  let b : ℤ := g 0 1
  let c : ℤ := g 1 0
  let d : ℤ := g 1 1
  let u : ℂ := (c : ℂ) * (z : ℂ) + d
  let Ω := cmComplexEmbedding D QuadraticAlgebra.omega
  let m := Q.toPositiveCMForm.orderConstant
  let n := R.toPositiveCMForm.orderConstant
  have hgw : g • z = w := hg
  have hmob : u * (w : ℂ) = (a : ℂ) * (z : ℂ) + b := by
    rw [← hgw]
    exact (cmPeriod_mobius_periods g z).2
  have hQ : Ω = (Q.a : ℂ) * (z : ℂ) + m := by
    simpa only [z, LevelSixCMForm.point_toPositiveCMForm] using
      Q.toPositiveCMForm.embeddedOmega hd hD
  have hQ' : Ω * (z : ℂ) = ((m : ℂ) - Q.b) * (z : ℂ) - Q.c := by
    simpa only [z, LevelSixCMForm.point_toPositiveCMForm] using
      Q.toPositiveCMForm.embeddedOmega_mul_point hd hD
  have hR : Ω = (R.a : ℂ) * (w : ℂ) + n := by
    simpa only [w, LevelSixCMForm.point_toPositiveCMForm] using
      R.toPositiveCMForm.embeddedOmega hd hD
  have hcoords :
      ((c * (m - Q.b) + d * Q.a : ℤ) : ℂ) * (z : ℂ) + ((d * m - c * Q.c : ℤ) : ℂ) =
        ((a * R.a + c * n : ℤ) : ℂ) * (z : ℂ) + ((b * R.a + d * n : ℤ) : ℂ) := by
    push_cast
    linear_combination (R.a : ℂ) * hmob + ((c : ℂ) * (z : ℂ) + (d : ℂ)) * hR -
      (c : ℂ) * hQ' - (d : ℂ) * hQ
  have he := (cmPeriod_int_coordinates_inj z hcoords).1
  have he' := congrArg (fun x : ℤ ↦ (x : ZMod 6)) he
  have hQa : (Q.a : ZMod 6) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr Q.level
  have hRa : (R.a : ZMod 6) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr R.level
  simp only [Int.cast_add, Int.cast_mul, Int.cast_sub, hQa, hRa, mul_zero, add_zero,
    zero_add] at he'
  have hmn : (m : ZMod 6) = (n : ZMod 6) := Q.orderConstant_modSix_eq_of_orientation hD R h
  have hcb : (c : ZMod 6) * (Q.b : ZMod 6) = 0 := by
    rw [← hmn, mul_sub, sub_eq_self] at he'
    exact he'
  have hdisc24 : (Q.b : ZMod 24) ^ 2 = 1 := by
    have hD' : (D : ZMod 24) = 23 := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hD
    rw [Q.square_middleCoeff, hD']
    decide
  have hdisc6 : (Q.b : ZMod 6) ^ 2 = 1 := by
    simpa only [map_pow, map_intCast, map_one] using
      congrArg (ZMod.castHom (show 6 ∣ 24 by decide) (ZMod 6)) hdisc24
  apply CongruenceSubgroup.Gamma0_mem.mpr
  change (c : ZMod 6) = 0
  calc
    (c : ZMod 6) = (c : ZMod 6) * (Q.b : ZMod 6) ^ 2 := by rw [hdisc6, mul_one]
    _ = 0 := by rw [pow_two, ← mul_assoc, hcb, zero_mul]

end NewmanParity
