module

public import NewmanParity.CMPrimeIdealAction

/-!
# Translation of the level-three coordinate by the class above two

On a fixed split orientation, the two degeneracies of an actual level-six
point give the same level-three coordinate function on two ideal classes.
The second class is the translate by the inverse of the selected prime
above two, and the prime above three is unchanged.
-/

public section

open NumberField UpperHalfPlane
open scoped MatrixGroups

namespace NewmanParity

/-- The selected eigendirection at a split level dividing 24 constrains an
integral equivalence of CM periods to lie in `Γ₀(n)`. -/
theorem PositiveCMForm.dvd_lowerLeft_of_smul_eq_of_orderConstant {D n : ℕ}
    (Q R : PositiveCMForm D) (hd : 0 < D) (hD : D % 24 = 23) (hn : n ∣ 24)
    (hQ : (n : ℤ) ∣ Q.a) (hR : (n : ℤ) ∣ R.a)
    (hmn : (Q.orderConstant : ZMod n) = (R.orderConstant : ZMod n))
    (g : SL(2, ℤ)) (hg : g • Q.point hd = R.point hd) : (n : ℤ) ∣ g 1 0 := by
  let z := Q.point hd
  let w := R.point hd
  let a : ℤ := g 0 0
  let b : ℤ := g 0 1
  let c : ℤ := g 1 0
  let d : ℤ := g 1 1
  let u : ℂ := (c : ℂ) * (z : ℂ) + d
  let Ω := cmComplexEmbedding D QuadraticAlgebra.omega
  let m := Q.orderConstant
  let m' := R.orderConstant
  have hgw : g • z = w := hg
  have hmob : u * (w : ℂ) = (a : ℂ) * (z : ℂ) + b := by
    rw [← hgw]
    exact (cmPeriod_mobius_periods g z).2
  have hΩQ : Ω = (Q.a : ℂ) * (z : ℂ) + m := Q.embeddedOmega hd hD
  have hΩQ' : Ω * (z : ℂ) = ((m : ℂ) - Q.b) * (z : ℂ) - Q.c :=
    Q.embeddedOmega_mul_point hd hD
  have hΩR : Ω = (R.a : ℂ) * (w : ℂ) + m' := R.embeddedOmega hd hD
  have hcoords :
      ((c * (m - Q.b) + d * Q.a : ℤ) : ℂ) * (z : ℂ) + ((d * m - c * Q.c : ℤ) : ℂ) =
        ((a * R.a + c * m' : ℤ) : ℂ) * (z : ℂ) + ((b * R.a + d * m' : ℤ) : ℂ) := by
    push_cast
    linear_combination (R.a : ℂ) * hmob + ((c : ℂ) * (z : ℂ) + (d : ℂ)) * hΩR -
      (c : ℂ) * hΩQ' - (d : ℂ) * hΩQ
  have he := congrArg (fun x : ℤ ↦ (x : ZMod n)) (cmPeriod_int_coordinates_inj z hcoords).1
  have hQa : (Q.a : ZMod n) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hQ
  have hRa : (R.a : ZMod n) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hR
  simp only [Int.cast_add, Int.cast_mul, Int.cast_sub, hQa, hRa, mul_zero, add_zero,
    zero_add] at he
  change (m : ZMod n) = (m' : ZMod n) at hmn
  rw [← hmn, mul_sub, sub_eq_self] at he
  exact (Q.isCoprime_level_middle hD n hn hQ).dvd_of_dvd_mul_right
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by simpa only [Int.cast_mul] using he))

/-- An integral equivalence preserving the selected eigendirection modulo
three lies in `Γ₀(3)`. -/
theorem PositiveCMForm.three_dvd_lowerLeft_of_smul_eq_of_orderConstant {D : ℕ}
    (Q R : PositiveCMForm D) (hd : 0 < D) (hD : D % 24 = 23)
    (hQ : (3 : ℤ) ∣ Q.a) (hR : (3 : ℤ) ∣ R.a)
    (hmn : (Q.orderConstant : ZMod 3) = (R.orderConstant : ZMod 3))
    (g : SL(2, ℤ)) (hg : g • Q.point hd = R.point hd) : (3 : ℤ) ∣ g 1 0 :=
  Q.dvd_lowerLeft_of_smul_eq_of_orderConstant R hd hD (by decide) hQ hR hmn g hg

/-- An ideal-class equality preserving the chosen eigendirection identifies
the actual analytic level-three values, not just their source `j`-invariants. -/
theorem PositiveCMForm.levelThreeAnalyticT_eq_of_idealClass_eq {D : ℕ} (Q R : PositiveCMForm D)
    (hd : 0 < D) (hD : D % 24 = 23) (hsq : Squarefree D)
    (hQ : (3 : ℤ) ∣ Q.a) (hR : (3 : ℤ) ∣ R.a)
    (hmn : (Q.orderConstant : ZMod 3) = (R.orderConstant : ZMod 3))
    (h : Q.idealClass hd hD hsq = R.idealClass hd hD hsq) :
    levelThreeAnalyticT (Q.point hd) = levelThreeAnalyticT (R.point hd) := by
  obtain ⟨g, hg⟩ := (Q.idealClass_eq_iff R hd hD hsq).mp h
  rw [← hg, levelThreeAnalyticT_smul g
    (Q.three_dvd_lowerLeft_of_smul_eq_of_orderConstant R hd hD hQ hR hmn g hg)]

/-- The second pullback at an actual level-six CM form is the first pullback
at the translated ideal class, provided the level-six orientation is fixed. -/
theorem LevelSixCMForm.levelThreeAnalyticT_double_eq_of_idealClass {D : ℕ}
    (hd : 0 < D) (hD : D % 24 = 23) (hsq : Squarefree D) (Q R : LevelSixCMForm D)
    (hor : Q.orientation = R.orientation)
    (hcl : R.toPositiveCMForm.idealClass hd hD hsq =
      Q.toPositiveCMForm.idealClass hd hD hsq / ClassGroup.mk (CMField D)
        (cmOrientedFractionalIdeal D hD hsq 2 (by decide) Q.toPositiveCMForm.orderConstant)) :
    levelThreeAnalyticT (scalePoint 2 (by decide) (Q.point hd)) =
      levelThreeAnalyticT (R.point hd) := by
  let S := Q.toPositiveCMForm
  have h₂ : (2 : ℤ) ∣ S.a := (show (2 : ℤ) ∣ 6 by decide).trans Q.level
  let T := S.scalePeriods 2 (by decide) h₂
  have hTa : (3 : ℤ) ∣ T.a := by
    obtain ⟨k, hk⟩ := Q.level
    exact ⟨k, by
      change S.a = 6 * k at hk
      rw [S.scalePeriods_a, hk]
      omega⟩
  have hTb : T.b = S.b := S.scalePeriods_b 2 (by decide) h₂
  have hTS : T.orderConstant = S.orderConstant := by
    have hh := T.two_mul_orderConstant hD
    have hh' := S.two_mul_orderConstant hD
    omega
  have hTR : (T.orderConstant : ZMod 3) = (R.toPositiveCMForm.orderConstant : ZMod 3) := by
    rw [hTS]
    simpa only [map_intCast] using congrArg (ZMod.castHom (show 3 ∣ 6 by decide) (ZMod 3))
      (Q.orderConstant_modSix_eq_of_orientation hD R hor)
  have hTpoint : T.point hd = scalePoint 2 (by decide) (Q.point hd) := by
    apply UpperHalfPlane.ext
    simpa only [coe_scalePoint, Int.cast_ofNat, Nat.cast_ofNat,
      LevelSixCMForm.point_toPositiveCMForm, T, S] using S.point_scalePeriods hd 2 (by decide) h₂
  rw [← hTpoint, LevelSixCMForm.point_toPositiveCMForm]
  apply T.levelThreeAnalyticT_eq_of_idealClass_eq R.toPositiveCMForm hd hD hsq hTa
    ((show (3 : ℤ) ∣ 6 by decide).trans R.level) hTR
  exact (S.idealClass_scalePeriods hd hD hsq 2 (by decide) (by decide) h₂).trans hcl.symm

end NewmanParity
