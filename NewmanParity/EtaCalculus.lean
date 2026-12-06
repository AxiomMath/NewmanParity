module

public import NewmanParity.EtaSeries
public import Mathlib.RingTheory.Derivation.Basic

/-!
# The Euler derivation on Laurent series

The coefficient formula for `Θ` gives the Leibniz rule and hence the chain
rule for polynomial substitutions in the two formal eta coordinates.
-/

public section

open scoped LaurentSeries

namespace NewmanParity

section CommRing

variable (R : Type*) [CommRing R]

private theorem support_eulerTheta_subset (f : LaurentSeries R) :
    (eulerTheta R f).support ⊆ f.support := by
  intro n hn
  simp only [HahnSeries.mem_support, coeff_eulerTheta] at hn ⊢
  exact right_ne_zero_of_mul hn

/-- The Euler derivation satisfies the product rule. -/
theorem eulerTheta_mul (f g : LaurentSeries R) :
    eulerTheta R (f * g) = f * eulerTheta R g + eulerTheta R f * g := by
  ext n
  rw [coeff_eulerTheta, HahnSeries.coeff_mul, HahnSeries.coeff_add,
    HahnSeries.coeff_mul_right' g.isPWO_support (support_eulerTheta_subset R g),
    HahnSeries.coeff_mul_left' f.isPWO_support (support_eulerTheta_subset R f),
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ij hij
  have h := (Finset.mem_antidiagonal.mp hij).2.2
  simp only [coeff_eulerTheta, ← h, Int.cast_add]
  ring

/-- The Euler operator as a derivation over the coefficient ring. -/
noncomputable def eulerDerivation : Derivation R (LaurentSeries R) (LaurentSeries R) where
  toFun := eulerTheta R
  map_add' f g := by
    ext n
    simp [coeff_eulerTheta, mul_add]
  map_smul' r f := by
    rw [Algebra.smul_def r f, HahnSeries.algebraMap_apply' (Γ := ℤ),
      PowerSeries.algebraMap_eq, HahnSeries.ofPowerSeries_C]
    ext n
    simp only [HahnSeries.C_apply, coeff_eulerTheta, HahnSeries.coeff_single_zero_mul,
      HahnSeries.coeff_smul, RingHom.id_apply, smul_eq_mul]
    ac_rfl
  map_one_eq_zero' := by
    change eulerTheta R 1 = 0
    ext n
    by_cases hn : n = 0 <;> simp [HahnSeries.coeff_one, hn]
  leibniz' f g := by
    change eulerTheta R (f * g) = f * eulerTheta R g + g * eulerTheta R f
    rw [eulerTheta_mul, mul_comm (g : LaurentSeries R)]

@[simp] theorem eulerDerivation_apply (f : LaurentSeries R) :
    eulerDerivation R f = eulerTheta R f := by
  rw [eulerDerivation]
  rfl

/-- The Euler chain rule for evaluating a polynomial at a Laurent series. -/
theorem eulerTheta_aeval (P : Polynomial R) (f : LaurentSeries R) :
    eulerTheta R (Polynomial.aeval f P) =
      Polynomial.aeval f (Polynomial.derivative P) * eulerTheta R f := by
  simpa only [eulerDerivation_apply, smul_eq_mul] using (eulerDerivation R).map_aeval P f

/-- The Euler chain rule in ring-hom evaluation notation. -/
theorem eulerTheta_eval₂ (P : Polynomial R) (f : LaurentSeries R) :
    eulerTheta R (P.eval₂ HahnSeries.C f) =
      P.derivative.eval₂ HahnSeries.C f * eulerTheta R f := by
  have hC : (algebraMap R (LaurentSeries R)) = HahnSeries.C := by
    ext r
    rw [HahnSeries.algebraMap_apply' (Γ := ℤ), PowerSeries.algebraMap_eq,
      HahnSeries.ofPowerSeries_C]
  simpa only [Polynomial.aeval_def, hC] using eulerTheta_aeval R P f

end CommRing

/-- Differentiation of the inverse Laurent series, including the zero case
under the totalized field inverse. -/
theorem eulerTheta_inv {K : Type*} [Field K] (f : LaurentSeries K) :
    eulerTheta K f⁻¹ = -(f⁻¹ ^ 2 * eulerTheta K f) := by
  simpa only [eulerDerivation_apply, smul_eq_mul, neg_mul] using
    (eulerDerivation K).leibniz_inv f

/-- If the Euler derivation fixes a Laurent series, its action on its natural
powers is multiplication by the exponent. -/
theorem eulerTheta_pow_of_fixed {R : Type*} [CommRing R]
    {f : LaurentSeries R} (hf : eulerTheta R f = f) (n : ℕ) :
    eulerTheta R (f ^ n) = (n : LaurentSeries R) * f ^ n := by
  induction n with
  | zero =>
    simpa only [pow_zero, Nat.cast_zero, zero_mul, eulerDerivation_apply] using
      (eulerDerivation R).map_one_eq_zero
  | succ n ih =>
    rw [pow_succ, eulerTheta_mul, hf, ih, Nat.cast_succ]
    ring

/-- Substitution of the level-three coordinate carries `X d/dX` to `q d/dq`. -/
theorem eulerTheta_eval₂_levelThreeT (P : Polynomial (ZMod 2)) :
    eulerTheta (ZMod 2) (P.eval₂ HahnSeries.C (levelThreeT (ZMod 2))) =
      (Polynomial.X * P.derivative).eval₂ HahnSeries.C (levelThreeT (ZMod 2)) := by
  rw [eulerTheta_eval₂, eulerTheta_levelThreeT_zmod_two, Polynomial.eval₂_mul,
    Polynomial.eval₂_X, mul_comm]

/-- At the reduced level-six coordinate the Euler derivative is the
ordinary polynomial derivative multiplied by the coordinate. -/
theorem eulerTheta_eval₂_levelSixJ (P : Polynomial (ZMod 2)) :
    eulerTheta (ZMod 2) (P.eval₂ HahnSeries.C (levelSixJ (ZMod 2))) =
      levelSixJ (ZMod 2) * P.derivative.eval₂ HahnSeries.C (levelSixJ (ZMod 2)) := by
  rw [eulerTheta_eval₂, eulerTheta_levelSixJ_zmod_two, mul_comm]

/-- The Euler logarithmic derivative of `t^h P(J)` separates into the
exponent contribution and the logarithmic derivative of `P(J)`. -/
theorem logDerivative_levelThreeT_pow_mul_eval₂_levelSixJ (h : ℕ)
    (P : Polynomial (ZMod 2))
    (hP : P.eval₂ HahnSeries.C (levelSixJ (ZMod 2)) ≠ 0) :
    let t := levelThreeT (ZMod 2)
    let J := levelSixJ (ZMod 2)
    let f := t ^ h * P.eval₂ HahnSeries.C J
    eulerTheta (ZMod 2) f / f = (h : LaurentSeries (ZMod 2)) +
      J * P.derivative.eval₂ HahnSeries.C J / P.eval₂ HahnSeries.C J := by
  have ht : levelThreeT (ZMod 2) ≠ 0 :=
    HahnSeries.ne_zero_of_coeff_ne_zero (show (levelThreeT (ZMod 2)).coeff (-1) ≠ 0 by simp)
  dsimp only
  rw [eulerTheta_mul, eulerTheta_pow_of_fixed eulerTheta_levelThreeT_zmod_two,
    eulerTheta_eval₂_levelSixJ]
  field_simp
  ring

end NewmanParity
