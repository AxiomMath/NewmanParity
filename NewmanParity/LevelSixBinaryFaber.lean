import NewmanParity.AdmissibilityEta
import NewmanParity.LaurentOrder
import NewmanParity.LevelOneIntegral
import NewmanParity.LevelSixFaber
import Definitions.Def_ModularCurve_X0
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Binary Faber identities at the level primes

At two the polar part commutes with squaring. At three, the two classical
coordinates on the level-three eta curve are reciprocal Laurent polynomials
in the eta coordinate. Their sum and product are powers of the reduced
level-six coordinate, so the sum of their classical Faber values is a
polynomial in that coordinate. Its entire polar part determines it.
-/

namespace NewmanParity

open Polynomial
open scoped BigOperators LaurentSeries

noncomputable section

private abbrev F := ZMod 2
private abbrev L := LaurentSeries F
private abbrev Q : PowerSeries F →+* L := HahnSeries.ofPowerSeries ℤ F
private abbrev q : L := Q PowerSeries.X
private abbrev qinv : L := HahnSeries.single (-1 : ℤ) 1
private abbrev t : L := levelThreeT F
private abbrev J : L := levelSixJ F

private local instance : CharP L 2 :=
  (HahnSeries.C (Γ := ℤ) (R := F)).charP_iff_charP 2 |>.mp inferInstance

private theorem q_mul_qinv : q * qinv = 1 := by
  rw [show q = HahnSeries.single (1 : ℤ) 1 from HahnSeries.ofPowerSeries_X,
    HahnSeries.single_mul_single]
  simp [HahnSeries.single_zero_one]

private theorem orderTop_levelSixJ_binary : J.orderTop = ((-1 : ℤ) : WithTop ℤ) := by
  let A := levelSixRegular F
  have ho : (Q A).orderTop = ((0 : ℤ) : WithTop ℤ) := by
    apply HahnSeries.orderTop_eq_of_le
    · rw [HahnSeries.mem_support]
      change (A : L).coeff ((0 : ℕ) : ℤ) ≠ 0
      rw [LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_zero_eq_constantCoeff_apply,
        constantCoeff_levelSixRegular]
      exact one_ne_zero
    · intro d hd
      by_contra! h
      exact (HahnSeries.mem_support _ _).mp hd (by
        change (A : L).coeff d = 0
        rw [PowerSeries.coeff_coe, ite_eq_left h])
  change (levelSixJ F).orderTop = _
  rw [levelSixJ_eq_single_mul_regular, HahnSeries.orderTop_mul, ho,
    HahnSeries.orderTop_single one_ne_zero]
  simp

private theorem coeff_coe_eq_zero_of_nonpos {A : PowerSeries F} (hA : A.constantCoeff = 0)
    {i : ℤ} (hi : i ≤ 0) : (Q A).coeff i = 0 := by
  change (A : L).coeff i = 0
  rw [PowerSeries.coeff_coe]
  by_cases h : i < 0
  · rw [ite_eq_left h]
  · rw [show i = 0 by omega, ite_eq_right (by decide)]
    change A.coeff 0 = 0
    rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply]

private theorem eq_of_same_levelSixPolarPart {P R : F[X]}
    (h : ∀ i : ℤ, i ≤ 0 → (P.eval₂ HahnSeries.C J).coeff i = (R.eval₂ HahnSeries.C J).coeff i) :
    P = R := by
  by_contra hn
  have ho := orderTop_eval₂_of_orderTop_eq_neg_one orderTop_levelSixJ_binary (sub_ne_zero.mpr hn)
  have hne := HahnSeries.coeff_orderTop_ne ho
  rw [eval₂_sub, HahnSeries.coeff_sub, h _ (by omega), sub_self] at hne
  exact hne rfl

/-- Squaring a binary level-six Faber polynomial doubles its index. -/
theorem levelSixFaber_double_modTwo (n : ℕ) :
    levelSixFaber (ZMod 2) (2 * n) = (levelSixFaber (ZMod 2) n) ^ 2 := by
  obtain ⟨A, hA, ha⟩ := eval₂_levelSixFaber_polar F (2 * n)
  obtain ⟨B, hB, hb⟩ := eval₂_levelSixFaber_polar F n
  apply eq_of_same_levelSixPolarPart
  intro i hi
  rw [eval₂_pow, ha, hb, add_pow_char _ _ 2, ← pow_mul, Nat.mul_comm n 2]
  simp only [HahnSeries.coeff_add, ← map_pow Q]
  rw [coeff_coe_eq_zero_of_nonpos hA hi, coeff_coe_eq_zero_of_nonpos (by simp [hB]) hi]

/-- The pole-removed integral level-one expansion `q E₄³/Δ`. -/
def classicalJRegularInt : PowerSeries ℤ :=
  E4SeriesInt ^ 3 * ((etaProduct ℤ) ^ 24).invOfUnit 1

/-- The binary level-one Faber polynomial uses the reduction of the
classical expansion, not the level-six Faber polynomial. -/
def levelOneBinaryFaber (n : ℕ) : (ZMod 2)[X] :=
  faberPolynomial (((etaProduct F) ^ 24).invOfUnit 1) n

/-- The binary series defining the level-one Faber polynomials is the
reduction of the integral series of `q E₄³/Δ`. -/
theorem map_classicalJRegularInt_modTwo :
    PowerSeries.map (Int.castRingHom (ZMod 2)) classicalJRegularInt =
      ((etaProduct (ZMod 2)) ^ 24).invOfUnit 1 := by
  rw [classicalJRegularInt, map_mul, map_pow, map_E4SeriesInt_modTwo, one_pow, one_mul,
    map_invOfUnit_one _ _ (by simp), map_pow, map_etaProduct]

private theorem classicalBinaryJ_eq_polar :
    (Q (deltaSeries F))⁻¹ = qinv * Q (((etaProduct F) ^ 24).invOfUnit 1) := by
  apply inv_eq_of_mul_eq_one_right
  rw [deltaSeries, map_mul, mul_mul_mul_comm, q_mul_qinv, ← map_mul,
    PowerSeries.mul_invOfUnit _ _ (by simp), map_one, mul_one]

private theorem qExpand_three_coe (B : PowerSeries F) :
    ModularCurve.qExpand F 3 (Q B) = Q (B.expand 3 (by decide)) := by
  ext i
  by_cases hi : (3 : ℤ) ∣ i
  · obtain ⟨k, rfl⟩ := hi
    rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, ModularCurve.qExpand_coeff_mul]
    change (B : L).coeff k = ((B.expand 3 (by decide) : PowerSeries F) : L).coeff (3 * k)
    by_cases hk : k < 0
    · rw [PowerSeries.coeff_coe, ite_eq_left hk, PowerSeries.coeff_coe, ite_eq_left (by omega)]
    · lift k to ℕ using le_of_not_gt hk
      rw [show (3 : ℤ) * k = ((3 * k : ℕ) : ℤ) by rw [Nat.cast_mul]; rfl,
        LaurentSeries.coeff_coe_powerSeries,
        LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_expand_mul]
  · rw [ModularCurve.qExpand_coeff_of_not_dvd 3 _ hi]
    change 0 = ((B.expand 3 (by decide) : PowerSeries F) : L).coeff i
    by_cases hn : i < 0
    · rw [PowerSeries.coeff_coe, ite_eq_left hn]
    · lift i to ℕ using le_of_not_gt hn
      rw [LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_expand]
      exact (ite_eq_right (by exact_mod_cast hi)).symm

private theorem qExpand_three_qinv (n : ℕ) :
    ModularCurve.qExpand F 3 (qinv ^ n) = qinv ^ (3 * n) := by
  rw [map_pow, show qinv = HahnSeries.single (-1 : ℤ) 1 from rfl, ModularCurve.qExpand_single,
    pow_mul]
  congr 1
  have h : (HahnSeries.single (-1 : ℤ) 1 : L) ^ 3 = HahnSeries.single (-3 : ℤ) 1 := by
    rw [show (3 : ℕ) = 2 + 1 by decide, pow_succ, pow_two,
      HahnSeries.single_mul_single, HahnSeries.single_mul_single]
    simp
  exact h.symm

private theorem levelOneBinaryFaber_polar (n : ℕ) :
    ∃ A : PowerSeries F, A.constantCoeff = 0 ∧
      (levelOneBinaryFaber n).eval₂ HahnSeries.C (Q (deltaSeries F))⁻¹ = qinv ^ n + Q A := by
  rw [classicalBinaryJ_eq_polar]
  exact eval₂_faberPolynomial_polar _ (by simp) n

private theorem levelOneBinaryFaber_dilate_three_polar (n : ℕ) :
    ∃ A : PowerSeries F, A.constantCoeff = 0 ∧
      (levelOneBinaryFaber n).eval₂ HahnSeries.C (Q (dilate 3 (deltaSeries F)))⁻¹ =
        qinv ^ (3 * n) + Q A := by
  obtain ⟨B, hB, hb⟩ := levelOneBinaryFaber_polar n
  refine ⟨B.expand 3 (by decide), ?_, ?_⟩
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_expand,
      ite_eq_left (dvd_zero 3), Nat.zero_div, PowerSeries.coeff_zero_eq_constantCoeff_apply, hB]
  · have h := congrArg (ModularCurve.qExpand F 3) hb
    rw [hom_eval₂, map_inv₀, qExpand_three_coe, map_add, qExpand_three_qinv,
      qExpand_three_coe] at h
    have hC : (ModularCurve.qExpand F 3).comp HahnSeries.C = HahnSeries.C :=
      RingHom.ext (ModularCurve.qExpand_C 3)
    simpa only [hC, dilate_eq_expand (d := 3) (by decide)] using h

/-- Power sums of the two classical coordinates whose elementary symmetric
functions over the reduced level-six coordinate `X` are `X³` and `X⁴`. -/
private def cubicPowerSum : ℕ → F[X]
  | 0 => 0
  | 1 => X ^ 3
  | n + 2 => X ^ 3 * cubicPowerSum (n + 1) + X ^ 4 * cubicPowerSum n

private theorem eval₂_cubicPowerSum {K : Type*} [Field K] [CharP K 2]
    (f : F →+* K) {x : K} (hx : x ≠ 0) (n : ℕ) :
    let r := x + x⁻¹
    let a := (x + 1) ^ 4 / x ^ 3
    let b := (x + 1) ^ 4 / x
    (cubicPowerSum n).eval₂ f r = a ^ n + b ^ n := by
  let r := x + x⁻¹
  let a := (x + 1) ^ 4 / x ^ 3
  let b := (x + 1) ^ 4 / x
  change (cubicPowerSum n).eval₂ f r = a ^ n + b ^ n
  have h₂ : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have h4 : (x + 1) ^ 4 = x ^ 4 + 1 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, add_pow_char _ _ 2, one_pow,
      add_pow_char _ _ 2, one_pow, ← pow_mul]
  have ha : a = x + (x⁻¹) ^ 3 := by
    dsimp only [a]
    rw [h4]
    field_simp
  have hb : b = x ^ 3 + x⁻¹ := by
    dsimp only [b]
    rw [h4]
    field_simp
  have hs : a + b = r ^ 3 := by
    rw [ha, hb]
    dsimp only [r]
    rw [show (3 : ℕ) = 2 + 1 by decide, pow_succ (x + x⁻¹) 2, add_pow_char _ _ 2]
    field_simp
    ring_nf
    rw [← mul_pow, mul_inv_cancel₀ hx, one_pow]
    ac_rfl
  have hp : a * b = r ^ 4 := by
    rw [ha, hb]
    dsimp only [r]
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, add_pow_char _ _ 2, add_pow_char _ _ 2]
    field_simp
    ring_nf
    simp [h₂]
  induction n using Nat.twoStepInduction with
  | zero => simp [cubicPowerSum, CharTwo.add_self_eq_zero]
  | one => rw [cubicPowerSum, eval₂_pow, eval₂_X, pow_one, pow_one, hs]
  | more n ih₀ ih₁ =>
    rw [cubicPowerSum, eval₂_add, eval₂_mul, eval₂_mul, eval₂_pow, eval₂_X, eval₂_pow,
      eval₂_X, ih₀, ih₁, ← hs, ← hp]
    simp only [pow_succ']
    linear_combination a * b * (a ^ n + b ^ n) * h₂

private def cubicTransfer (P : F[X]) : F[X] :=
  ∑ i ∈ Finset.range (P.natDegree + 1), Polynomial.C (P.coeff i) * cubicPowerSum i

private theorem eval₂_cubicTransfer {K : Type*} [Field K] [CharP K 2]
    (f : F →+* K) {x : K} (hx : x ≠ 0) (P : F[X]) :
    (cubicTransfer P).eval₂ f (x + x⁻¹) =
      P.eval₂ f ((x + 1) ^ 4 / x ^ 3) + P.eval₂ f ((x + 1) ^ 4 / x) := by
  classical
  conv_rhs => rw [eval₂_eq_sum_range, eval₂_eq_sum_range, ← Finset.sum_add_distrib]
  rw [cubicTransfer, eval₂_finsetSum]
  apply Finset.sum_congr rfl
  intro i _
  rw [eval₂_mul, eval₂_C, eval₂_cubicPowerSum f hx i, mul_add]

private theorem t_ne_zero : t ≠ 0 := by
  intro hz
  have ht := order_levelThreeT F
  change t.order = -1 at ht
  rw [hz, HahnSeries.order_zero] at ht
  omega

private theorem binary_j_coordinates :
    (Q (deltaSeries F))⁻¹ = (t + 1) ^ 4 / t ^ 3 ∧
      (Q (dilate 3 (deltaSeries F)))⁻¹ = (t + 1) ^ 4 / t := by
  have h := oddSquareTheta_levelThreeT_identities
  rw [oddSquareTheta_eq_X_mul_etaProduct_pow_twentyfour] at h
  change Q (deltaSeries F) = t ^ 3 / (1 + t) ^ 4 ∧
    Q (dilate 3 (deltaSeries F)) = t / (1 + t) ^ 4 at h
  rw [h.1, h.2, inv_div, inv_div, add_comm (1 : L)]
  exact ⟨rfl, rfl⟩

private theorem cubicTransfer_levelOneBinaryFaber (n : ℕ) :
    cubicTransfer (levelOneBinaryFaber n) = levelSixFaber F (3 * n) + levelSixFaber F n := by
  obtain ⟨A, hA, ha⟩ := levelOneBinaryFaber_polar n
  obtain ⟨B, hB, hb⟩ := levelOneBinaryFaber_dilate_three_polar n
  obtain ⟨C, hC, hc⟩ := eval₂_levelSixFaber_polar F (3 * n)
  obtain ⟨D, hD, hd⟩ := eval₂_levelSixFaber_polar F n
  apply eq_of_same_levelSixPolarPart
  intro i hi
  have h : (cubicTransfer (levelOneBinaryFaber n)).eval₂ HahnSeries.C J =
      (qinv ^ n + Q A) + (qinv ^ (3 * n) + Q B) := by
    rw [show J = t + t⁻¹ from levelSixJ_zmod_two_eq_levelThreeT_add_inv,
      eval₂_cubicTransfer _ t_ne_zero,
      ← binary_j_coordinates.1, ← binary_j_coordinates.2, ha, hb]
  rw [h, eval₂_add, hc, hd]
  simp only [HahnSeries.coeff_add, coeff_coe_eq_zero_of_nonpos hA hi,
    coeff_coe_eq_zero_of_nonpos hB hi, coeff_coe_eq_zero_of_nonpos hC hi,
    coeff_coe_eq_zero_of_nonpos hD hi, add_comm]

/-- The binary level-three degeneracy identity for the actual normalized
level-six Faber polynomials, using the two classical coordinates at `x`. -/
theorem eval₂_levelSixFaber_triple_add_modTwo {K : Type*} [Field K] [CharP K 2]
    (f : ZMod 2 →+* K) {x : K} (hx : x ≠ 0) (n : ℕ) :
    (levelSixFaber (ZMod 2) (3 * n)).eval₂ f (x + x⁻¹) +
      (levelSixFaber (ZMod 2) n).eval₂ f (x + x⁻¹) =
      (levelOneBinaryFaber n).eval₂ f ((x + 1) ^ 4 / x ^ 3) +
        (levelOneBinaryFaber n).eval₂ f ((x + 1) ^ 4 / x) := by
  rw [← eval₂_add, ← cubicTransfer_levelOneBinaryFaber, eval₂_cubicTransfer f hx]

end

end NewmanParity
