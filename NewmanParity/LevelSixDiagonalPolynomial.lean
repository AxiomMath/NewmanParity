module

public import NewmanParity.LevelSixDeterminantCusps
public import NewmanParity.LevelSixAnalyticDescent
import NewmanParity.LevelSixDiagonalOrder
import all NewmanParity.LevelSixDeterminantDiagonal
import Mathlib.Tactic.Positivity

/-!
# Polynomiality of the actual determinant diagonal

All determinant-coset factors grow at a rate bounded by the determinant
in the width-one cusp coordinate. After descending through the actual
Hauptmodul, the resulting entire function has polynomial growth.
-/

public section

open Complex Filter UpperHalfPlane Topology
open scoped BigOperators

namespace NewmanParity

private noncomputable def diagonalCuspQ (z : ℍ) : ℂ := Function.Periodic.qParam 1 (z : ℂ)

private theorem eventually_diagonalCuspJ_norm_lt : ∀ᶠ z : ℍ in atImInfty,
    ‖diagonalCuspQ z * levelSixAnalyticJ z‖ < 2 := by
  have h := (tendsto_qParam_mul_levelSixAnalyticJ_sub 0).norm
  exact (by simpa only [diagonalCuspQ, sub_zero, norm_one] using h :
    Tendsto (fun z : ℍ ↦ ‖diagonalCuspQ z * levelSixAnalyticJ z‖) atImInfty (𝓝 1))
    |>.eventually_lt tendsto_const_nhds (by norm_num)

private theorem eventually_diagonalCuspJ_norm_gt : ∀ᶠ z : ℍ in atImInfty,
    (1 / 2 : ℝ) < ‖diagonalCuspQ z * levelSixAnalyticJ z‖ := by
  have h := (tendsto_qParam_mul_levelSixAnalyticJ_sub 0).norm
  exact tendsto_const_nhds.eventually_lt
    (by simpa only [diagonalCuspQ, sub_zero, norm_one] using h) (by norm_num)

private theorem diagonalCuspQ_pow_norm_le {z v : ℍ} {n : ℕ} (h : v.im ≤ n * z.im) :
    ‖diagonalCuspQ z ^ n‖ ≤ ‖diagonalCuspQ v‖ := by
  simp only [diagonalCuspQ, norm_pow, Function.Periodic.norm_qParam, div_one,
    ← Real.exp_natCast_mul, Real.exp_le_exp]
  change (n : ℝ) * (-2 * Real.pi * z.im) ≤ -2 * Real.pi * v.im
  calc
    _ = (-2 * Real.pi) * ((n : ℝ) * z.im) := by ring
    _ ≤ _ := mul_le_mul_of_nonpos_left h (by linarith [Real.pi_pos])

private theorem eventually_norm_q_mul_determinant_J {n : ℕ} (hn : 0 < n)
    (A : LevelSixDeterminantMatrix n) : ∀ᶠ z : ℍ in atImInfty,
      ‖diagonalCuspQ z ^ n * levelSixAnalyticJ (A.realMatrix hn • z)‖ ≤ 2 := by
  obtain ⟨a, b, d, w, j, ha, hd, _, _, had, hw, _, hJ⟩ := A.exists_analytic_cusp_coordinate hn
  let F (z : ℍ) : ℂ := ((a : ℂ) * (z : ℂ) + (b : ℂ) + (d : ℂ) * j) / ((d : ℂ) * w)
  let V (z : ℍ) := ofComplex (F z)
  let s : ℝ := a / (d * w)
  have hs : 0 < s := div_pos (by exact_mod_cast ha)
    (mul_pos (by exact_mod_cast hd) (by exact_mod_cast hw))
  have him (z : ℍ) : im (F z) = s * z.im := by
    simp only [F, ← ofReal_intCast, ← ofReal_natCast, ← ofReal_mul, div_ofReal_im, add_im,
      ofReal_im, add_zero, mul_im, zero_mul, ofReal_re, s]
    change (a : ℝ) * z.im / ((d : ℝ) * w) = (a : ℝ) / ((d : ℝ) * w) * z.im
    ring
  have hV (z : ℍ) : (V z).im = s * z.im := by
    have hp := mul_pos hs z.im_pos
    rw [← him z] at hp
    simp only [V, ofComplex_apply_of_im_pos hp]
    exact him z
  have hVinf : Tendsto V atImInfty atImInfty := by
    rw [atImInfty, tendsto_comap_iff]
    simpa only [Function.comp_def, hV] using
      (tendsto_comap.const_mul_atTop hs : Tendsto (fun z : ℍ ↦ s * z.im)
        (comap UpperHalfPlane.im atTop) atTop)
  have hsle : s ≤ n := by
    have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast (show (1 : ℤ) ≤ d by omega)
    have hw₁ : (1 : ℝ) ≤ w := by exact_mod_cast (show 1 ≤ w by omega)
    have ha₀ : (0 : ℝ) < a := by exact_mod_cast ha
    have hdw : (1 : ℝ) ≤ (d : ℝ) * w := one_le_mul_of_one_le_of_one_le hd₁ hw₁
    have had' : (a : ℝ) * d = n := by exact_mod_cast had
    calc
      s ≤ (a : ℝ) := div_le_self ha₀.le hdw
      _ ≤ (a : ℝ) * d := le_mul_of_one_le_right ha₀.le hd₁
      _ = n := had'
  filter_upwards [hVinf.eventually eventually_diagonalCuspJ_norm_lt] with z hz
  have hq := diagonalCuspQ_pow_norm_le (n := n) (z := z)
    (show (V z).im ≤ n * z.im from hV z ▸ mul_le_mul_of_nonneg_right hsle z.im_pos.le)
  have hr : levelSixAnalyticJ (A.realMatrix hn • z) = levelSixAnalyticJ (V z) := hJ z
  rw [hr, norm_mul]
  exact (mul_le_mul_of_nonneg_right hq (norm_nonneg _)).trans
    (by simpa only [norm_mul] using hz.le)

private theorem eventually_norm_q_mul_diagonalFactor {n : ℕ} (hn : 0 < n)
    (C : LevelSixDeterminantCoset n) : ∀ᶠ z : ℍ in atImInfty,
      ‖diagonalCuspQ z ^ n * levelSixDeterminantDiagonalFactor hn C z‖ ≤ 4 := by
  let A := Quotient.out C
  filter_upwards [eventually_diagonalCuspJ_norm_lt, eventually_norm_q_mul_determinant_J hn A]
    with z h₁ h₂
  have hq := diagonalCuspQ_pow_norm_le (n := n) (z := z) (v := z) (by
    have h : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    exact le_mul_of_one_le_left z.im_pos.le h)
  have h₃ : ‖diagonalCuspQ z ^ n * levelSixAnalyticJ z‖ ≤ 2 := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right hq (norm_nonneg _)).trans
      (by simpa only [norm_mul] using h₁.le)
  rw [levelSixDeterminantDiagonalFactor_out, mul_sub]
  exact (norm_sub_le _ _).trans (by linarith)

/-- The actual reduced diagonal product is a polynomial in the eta Hauptmodul,
with a coarse degree bound valid even for determinants divisible by six. -/
theorem exists_levelSixDeterminantDiagonalPolynomial {n : ℕ} (hn : 0 < n) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ n * Nat.card (LevelSixMovingDeterminantCoset hn) ∧
      ∀ z : ℍ, P.eval (levelSixAnalyticJ z) = levelSixDeterminantDiagonalProduct hn z := by
  classical
  let : Finite (LevelSixDeterminantCoset n) := finite_levelSixDeterminantCoset hn
  let : Fintype (LevelSixMovingDeterminantCoset hn) := Fintype.ofFinite _
  let m := Fintype.card (LevelSixMovingDeterminantCoset hn)
  let N := n * m
  let D := levelSixDeterminantDiagonalProduct hn
  have hfinite : ∀ᶠ z : ℍ in atImInfty, ∀ C : LevelSixMovingDeterminantCoset hn,
      ‖diagonalCuspQ z ^ n * levelSixDeterminantDiagonalFactor hn C.val z‖ ≤ 4 :=
    Filter.eventually_all.mpr fun C ↦ eventually_norm_q_mul_diagonalFactor hn C.val
  have hbound : ∀ᶠ z : ℍ in atImInfty, ‖D z‖ ≤ (4 : ℝ) ^ m * 2 ^ N * ‖levelSixAnalyticJ z‖ ^ N := by
    filter_upwards [hfinite, eventually_diagonalCuspJ_norm_gt] with z hz hj
    let q := diagonalCuspQ z
    have hprod : ‖q ^ N * D z‖ ≤ (4 : ℝ) ^ m := by
      rw [show N = n * m from rfl, pow_mul]
      change ‖(q ^ n) ^ m * ∏ C : LevelSixMovingDeterminantCoset hn,
        levelSixDeterminantDiagonalFactor hn C.val z‖ ≤ (4 : ℝ) ^ m
      have hqprod : (∏ _ : LevelSixMovingDeterminantCoset hn, q ^ n) = (q ^ n) ^ m := by
        simp only [Finset.prod_const, Finset.card_univ, m]
      rw [← hqprod, ← Finset.prod_mul_distrib, norm_prod]
      exact (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun C _ ↦ hz C)).trans_eq
        (by simp only [Finset.prod_const, Finset.card_univ, m])
    have hq : 0 < ‖q‖ ^ N := pow_pos (norm_pos_iff.mpr (Function.Periodic.qParam_ne_zero _)) _
    have hj' : (1 : ℝ) ≤ 2 * ‖q‖ * ‖levelSixAnalyticJ z‖ := by
      rw [norm_mul] at hj
      linarith [hj.le]
    have hp : (1 : ℝ) ≤ 2 ^ N * ‖q‖ ^ N * ‖levelSixAnalyticJ z‖ ^ N := by
      rw [← mul_pow, ← mul_pow]
      exact one_le_pow₀ hj'
    rw [norm_mul, norm_pow] at hprod
    apply le_of_mul_le_mul_left ?_ hq
    calc
      ‖q‖ ^ N * ‖D z‖ ≤ (4 : ℝ) ^ m := hprod
      _ ≤ (4 : ℝ) ^ m * (2 ^ N * ‖q‖ ^ N * ‖levelSixAnalyticJ z‖ ^ N) :=
        le_mul_of_one_le_right (by positivity) hp
      _ = ‖q‖ ^ N * (4 ^ m * 2 ^ N * ‖levelSixAnalyticJ z‖ ^ N) := by ring
  rw [atImInfty, eventually_comap, eventually_atTop] at hbound
  obtain ⟨Y, hY⟩ := hbound
  obtain ⟨R, hR⟩ := exists_levelSix_representative_high_of_norm_gt Y
  have hpoly := exists_polynomial_levelSixAnalyticJ (F := D) (N := N)
    (C := (4 : ℝ) ^ m * 2 ^ N) (R := R + 1)
    (fun z ↦ analyticAt_levelSixDeterminantDiagonalProduct hn z)
    (levelSixDeterminantDiagonalProduct_invariant hn) (by
      intro z hz
      obtain ⟨g, hg⟩ := hR z (by linarith)
      have h := hY (g.val z).im hg.le (g.val z) rfl
      simpa only [D, levelSixDeterminantDiagonalProduct_invariant hn g,
        levelSixAnalyticJ_invariant g.property] using h)
  simpa only [N, m, Nat.card_eq_fintype_card] using hpoly

end NewmanParity
