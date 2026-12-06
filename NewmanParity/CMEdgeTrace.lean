import NewmanParity.CMEdgePullback
import NewmanParity.CMTraceCuspArithmetic
import NewmanParity.FaberTrace

/-!
# Logarithmic derivative of the actual reciprocal gcd

The regular normalized trace argument is `q^h P(J)`. The univariate
comparison identifies `G(t)` with `t^h P(J)`. In characteristic two the
Euler operator fixes both `q` and `t`, so the logarithmic derivatives
of these two normalizations agree. This does not assert the arithmetic
identity for the positive partition coefficients.
-/

open Polynomial PowerSeries
open scoped LaurentSeries

namespace NewmanParity

private theorem coe_regularLogDerivative_eq {L : Type*} [Field L] (A : PowerSeries L)
    (hA : A.constantCoeff = 1) (hzero : (A : LaurentSeries L) ≠ 0) :
    (regularLogDerivative A : LaurentSeries L) =
      eulerTheta L (A : LaurentSeries L) / (A : LaurentSeries L) := by
  apply (eq_div_iff hzero).mpr
  rw [regularLogDerivative, eulerTheta_coe, ← PowerSeries.coe_mul, mul_assoc,
    invOfUnit_mul _ _ hA, mul_one]

private theorem neg_eq_self_laurent_two (x : LaurentSeries (ZMod 2)) : -x = x := by
  ext n
  rw [HahnSeries.coeff_neg]
  exact (show ∀ a : ZMod 2, -a = a by decide) _

private theorem eulerTheta_coe_X_two :
    eulerTheta (ZMod 2) (↑(PowerSeries.X : PowerSeries (ZMod 2)) : LaurentSeries (ZMod 2)) =
      (↑(PowerSeries.X : PowerSeries (ZMod 2)) : LaurentSeries (ZMod 2)) := by
  rw [HahnSeries.ofPowerSeries_X]
  ext n
  by_cases hn : n = 1 <;> simp [hn]

private theorem logDerivative_pow_mul_of_fixed (v B : LaurentSeries (ZMod 2))
    (hv : v ≠ 0) (hB : B ≠ 0) (hvθ : eulerTheta (ZMod 2) v = v) (n : ℕ) :
    eulerTheta (ZMod 2) (v ^ n * B) / (v ^ n * B) =
      (n : LaurentSeries (ZMod 2)) + eulerTheta (ZMod 2) B / B := by
  rw [eulerTheta_mul, eulerTheta_pow_of_fixed hvθ]
  field_simp
  ring

private theorem coe_normalizedTraceSeries_ne_zero {L : Type*} [Field L]
    {P : Polynomial L} (hP : P.Monic) : (normalizedTraceSeries P : LaurentSeries L) ≠ 0 := by
  apply HahnSeries.ne_zero_of_coeff_ne_zero (g := ((0 : ℕ) : ℤ))
  rw [LaurentSeries.coeff_coe_powerSeries, coeff_zero_eq_constantCoeff_apply,
    constantCoeff_normalizedTraceSeries hP]
  exact one_ne_zero

private theorem eval₂_levelSixJ_ne_zero {P : Polynomial (ZMod 2)} (hP : P.Monic) :
    P.eval₂ HahnSeries.C (levelSixJ (ZMod 2)) ≠ 0 := by
  intro h
  have hn := coe_normalizedTraceSeries_ne_zero hP
  rw [coe_normalizedTraceSeries_eq, h, mul_zero] at hn
  exact hn rfl

private theorem eval₂_etaReciprocalPullback_levelThreeT {P : Polynomial (ZMod 2)} (hP : P.Monic)
    (ht : levelThreeT (ZMod 2) ≠ 0) :
    (etaReciprocalPullback P).eval₂ HahnSeries.C (levelThreeT (ZMod 2)) =
      (levelThreeT (ZMod 2)) ^ P.natDegree * P.eval₂ HahnSeries.C (levelSixJ (ZMod 2)) := by
  rw [eval₂_etaReciprocalPullback HahnSeries.C _ hP ht,
    ← levelSixJ_zmod_two_eq_levelThreeT_add_inv]

private theorem coe_neg_regularLogDerivative_normalizedTraceSeries_eq_etaPullback
    {P : Polynomial (ZMod 2)} (hP : P.Monic) :
    ((-regularLogDerivative (normalizedTraceSeries P) : PowerSeries (ZMod 2)) :
      LaurentSeries (ZMod 2)) =
      (Polynomial.X * (etaReciprocalPullback P).derivative).eval₂ HahnSeries.C
          (levelThreeT (ZMod 2)) /
        (etaReciprocalPullback P).eval₂ HahnSeries.C (levelThreeT (ZMod 2)) := by
  let q := ((PowerSeries.X : PowerSeries (ZMod 2)) : LaurentSeries (ZMod 2))
  let t := levelThreeT (ZMod 2)
  let B := P.eval₂ HahnSeries.C (levelSixJ (ZMod 2))
  have hq : q ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero
    (show q.coeff 1 ≠ 0 by simp [q, HahnSeries.ofPowerSeries_X])
  have ht : t ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero
    (show t.coeff (-1) ≠ 0 by simp [t])
  have hB : B ≠ 0 := eval₂_levelSixJ_ne_zero hP
  rw [PowerSeries.coe_neg, neg_eq_self_laurent_two,
    coe_regularLogDerivative_eq _ (constantCoeff_normalizedTraceSeries hP)
      (coe_normalizedTraceSeries_ne_zero hP), coe_normalizedTraceSeries_eq,
    ← eulerTheta_eval₂_levelThreeT, eval₂_etaReciprocalPullback_levelThreeT hP ht]
  exact (logDerivative_pow_mul_of_fixed q B hq hB eulerTheta_coe_X_two P.natDegree).trans
    (logDerivative_pow_mul_of_fixed t B ht hB eulerTheta_levelThreeT_zmod_two P.natDegree).symm

private theorem map_sub_regularLogDerivative_cancel {R S : Type*} [CommRing R] [CommRing S]
    [Nontrivial S] (f : R →+* S) {P : Polynomial R} (hP : P.Monic) (n : ℕ) :
    PowerSeries.map f ((n : PowerSeries R) - regularLogDerivative (normalizedTraceSeries P) -
      PowerSeries.C (n : R)) = -regularLogDerivative (normalizedTraceSeries (P.map f)) := by
  rw [map_natCast PowerSeries.C, sub_right_comm, sub_self, zero_sub, map_neg,
    map_regularLogDerivative f _ (constantCoeff_normalizedTraceSeries hP),
    map_normalizedTraceSeries f hP]

/-- The corrected expansion of the actual analytic CM trace, at the cusp
at infinity and in characteristic two, is `tG'(t)/G(t)`. -/
theorem map_cmTraceSeriesInt_sub_classNumber_eq_edgeLogDerivative {D : ℕ}
    (hd : 0 < D) (hD : D % 24 = 23) (hsq : Squarefree D) :
    let G := edgePolynomial (cmHilbertClassPolynomialModTwo D hD hsq)
    let t := levelThreeT (ZMod 2)
    ((PowerSeries.map (Int.castRingHom (ZMod 2))
        (cmTraceSeriesInt hd hD hsq - PowerSeries.C (cmClassNumber D : ℤ))) :
          LaurentSeries (ZMod 2)) =
      (Polynomial.X * G.derivative).eval₂ HahnSeries.C t / G.eval₂ HahnSeries.C t := by
  let P₀ := cmLevelSixClassPolynomialInt hd hD hsq
  let f := Int.castRingHom (ZMod 2)
  have hP₀ : P₀.Monic := monic_cmLevelSixClassPolynomialInt hd hD hsq
  have htrace :
      PowerSeries.map f (cmTraceSeriesInt hd hD hsq - PowerSeries.C (cmClassNumber D : ℤ)) =
        -regularLogDerivative (normalizedTraceSeries (P₀.map f)) :=
    map_sub_regularLogDerivative_cancel f hP₀ (cmClassNumber D)
  have hpoly : edgePolynomial (cmHilbertClassPolynomialModTwo D hD hsq) =
      etaReciprocalPullback (P₀.map f) :=
    edgePolynomial_C_D_eq_etaReciprocalPullback hd hD hsq
  dsimp only
  rw [htrace, hpoly]
  exact coe_neg_regularLogDerivative_normalizedTraceSeries_eq_etaPullback (hP₀.map f)

/-- The logarithmic derivative of the actual edge polynomial, evaluated at
the reduced eta coordinate, also has the class-polynomial expression. -/
theorem edgeLogDerivative_eq_levelSixClassPolynomial {D : ℕ}
    (hd : 0 < D) (hD : D % 24 = 23) (hsq : Squarefree D) :
    let G := edgePolynomial (cmHilbertClassPolynomialModTwo D hD hsq)
    let P := (cmLevelSixClassPolynomialInt hd hD hsq).map (Int.castRingHom (ZMod 2))
    let t := levelThreeT (ZMod 2)
    let x := t + t⁻¹
    (Polynomial.X * G.derivative).eval₂ HahnSeries.C t / G.eval₂ HahnSeries.C t =
      (cmClassNumber D : LaurentSeries (ZMod 2)) +
        x * P.derivative.eval₂ HahnSeries.C x / P.eval₂ HahnSeries.C x := by
  let P := (cmLevelSixClassPolynomialInt hd hD hsq).map (Int.castRingHom (ZMod 2))
  have hP : P.Monic := (monic_cmLevelSixClassPolynomialInt hd hD hsq).map _
  have hPdeg : P.natDegree = cmClassNumber D := by
    dsimp only [P]
    rw [Polynomial.natDegree_map_of_leadingCoeff_ne_zero,
      natDegree_cmLevelSixClassPolynomialInt hd hD hsq]
    rw [(monic_cmLevelSixClassPolynomialInt hd hD hsq).leadingCoeff, map_one]
    exact one_ne_zero
  have ht : levelThreeT (ZMod 2) ≠ 0 :=
    HahnSeries.ne_zero_of_coeff_ne_zero (g := -1) (by simp)
  dsimp only
  rw [← levelSixJ_zmod_two_eq_levelThreeT_add_inv,
    edgePolynomial_C_D_eq_etaReciprocalPullback hd hD hsq, ← eulerTheta_eval₂_levelThreeT,
    eval₂_etaReciprocalPullback_levelThreeT hP ht, hPdeg]
  exact logDerivative_levelThreeT_pow_mul_eval₂_levelSixJ _ P (eval₂_levelSixJ_ne_zero hP)

end NewmanParity
