module

public import NewmanParity.EtaSeries
public import NewmanParity.AdmissibilitySeries
public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Data.Nat.Choose.Basic

/-!
# Jacobi’s cube identity in characteristic two

The Gaussian coefficients are defined by the q-Pascal recursion. The
finite product coefficient theorem and its denominator-cleared closed
form hold over arbitrary commutative rings. Differentiation of the finite
product and coefficient stabilization give the cube identity and the
odd-square expansion of the formal eta discriminant in characteristic two.
-/

public section

namespace NewmanParity

open Polynomial
open scoped BigOperators

section CommRing

variable {R : Type*} [CommRing R]

/-- The Gaussian binomial coefficients, evaluated at `q`. -/
@[expose] def gaussianCoefficient (q : R) : ℕ → ℕ → R
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => gaussianCoefficient q n (k + 1) + q ^ (n - k) * gaussianCoefficient q n k

@[simp] theorem gaussianCoefficient_zero_right (q : R) (n : ℕ) :
    gaussianCoefficient q n 0 = 1 := by
  cases n <;> rfl

@[simp] theorem gaussianCoefficient_of_lt (q : R) {n k : ℕ} (h : n < k) :
    gaussianCoefficient q n k = 0 := by
  induction n generalizing k with
  | zero => cases k <;> simp_all [gaussianCoefficient]
  | succ n ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simp [gaussianCoefficient, ih (k := k + 1) (by omega), ih (k := k) (by omega)]

@[simp] theorem gaussianCoefficient_diag (q : R) (n : ℕ) :
    gaussianCoefficient q n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [gaussianCoefficient, ih]

/-- Finite product `(q; q)_n`. -/
@[expose] def qFactorial (q : R) (n : ℕ) : R :=
  ∏ i ∈ Finset.range n, (1 - q ^ (i + 1))

@[simp] theorem qFactorial_zero (q : R) : qFactorial q 0 = 1 := by simp [qFactorial]

@[simp] theorem qFactorial_succ (q : R) (n : ℕ) :
    qFactorial q (n + 1) = qFactorial q n * (1 - q ^ (n + 1)) := by
  simp only [qFactorial, Finset.prod_range_succ]

/-- The Gaussian binomial factorial formula, without any division. -/
theorem gaussianCoefficient_mul_qFactorial (q : R) {n k : ℕ} (hk : k ≤ n) :
    gaussianCoefficient q n k * (qFactorial q k * qFactorial q (n - k)) = qFactorial q n := by
  induction n generalizing k with
  | zero => interval_cases k; simp
  | succ n ih =>
    by_cases hdiag : k = n + 1
    · subst k
      simp
    cases k with
    | zero => simp
    | succ k =>
      have hk' : k + 1 ≤ n := by omega
      have htail : qFactorial q (n - k) =
          qFactorial q (n - (k + 1)) * (1 - q ^ (n - k)) := by
        conv_lhs => rw [show n - k = n - (k + 1) + 1 by omega, qFactorial_succ]
        rw [show n - (k + 1) + 1 = n - k by omega]
      have hpow : q ^ (n - k) * q ^ (k + 1) = q ^ (n + 1) := by
        rw [← pow_add, show n - k + (k + 1) = n + 1 by omega]
      rw [Nat.succ_sub_succ_eq_sub, gaussianCoefficient, qFactorial_succ q n]
      calc
        _ = gaussianCoefficient q n (k + 1) *
              (qFactorial q (k + 1) * qFactorial q (n - (k + 1))) * (1 - q ^ (n - k)) +
            q ^ (n - k) * (gaussianCoefficient q n k *
              (qFactorial q k * qFactorial q (n - k))) * (1 - q ^ (k + 1)) := by
            rw [htail, qFactorial_succ q k]
            ring
        _ = _ := by
          rw [ih hk', ih (k := k) (by omega), ← hpow]
          ring

/-- The coefficient of the product `∏ (1 + q^i X)` is the Gaussian
binomial coefficient times `q ^ (k.choose 2)`. -/
theorem coeff_prod_one_add_C_pow_mul_X (q : R) (n k : ℕ) :
    (∏ i ∈ Finset.range n, (1 + C (q ^ i) * X)).coeff k =
      gaussianCoefficient q n k * q ^ (k.choose 2) := by
  induction n generalizing k with
  | zero => cases k <;> simp [gaussianCoefficient, coeff_one]
  | succ n ih =>
    rw [Finset.prod_range_succ, mul_add, mul_one, coeff_add]
    cases k with
    | zero =>
      rw [← mul_assoc, coeff_mul_X_zero, add_zero, ih]
      simp
    | succ k =>
      rw [← mul_assoc, coeff_mul_X, coeff_mul_C, ih (k + 1), ih k, gaussianCoefficient]
      have htri : (k + 1).choose 2 = k.choose 2 + k := by
        simpa [Nat.add_comm] using (Nat.choose_succ_succ k 1)
      by_cases hk : k ≤ n
      · have hmul : q ^ (n - k) * q ^ k = q ^ n := by rw [← pow_add, Nat.sub_add_cancel hk]
        rw [htri, pow_add]
        calc
          _ = gaussianCoefficient q n (k + 1) * (q ^ k.choose 2 * q ^ k) +
              gaussianCoefficient q n k * q ^ k.choose 2 * (q ^ (n - k) * q ^ k) := by rw [hmul]
          _ = _ := by ring
      · simp [gaussianCoefficient_of_lt q (show n < k by omega)]

end CommRing

/-- The `i`-th triangular number. -/
@[expose] def triangularIndex (i : ℕ) : ℕ := (i + 1).choose 2

private theorem triangularIndex_succ (i : ℕ) :
    triangularIndex (i + 1) = triangularIndex i + (i + 1) := by
  simpa [triangularIndex, Nat.add_comm] using Nat.choose_succ_succ (i + 1) 1

private theorem two_mul_choose_two (i : ℕ) :
    2 * (i.choose 2 : ℤ) = (i : ℤ) * ((i : ℤ) - 1) := by
  induction i with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ n 1, Nat.choose_one_right, Nat.cast_add, Nat.cast_succ]
    linarith [show ((n : ℤ) + 1) * ((n : ℤ) + 1 - 1) =
      (n : ℤ) * ((n : ℤ) - 1) + 2 * n by ring]

private theorem choose_exp_left {n i : ℕ} (hi : i ≤ n) :
    (triangularIndex n : ℤ) + ((n - i).choose 2 : ℤ) + (-(n : ℤ)) * (n - i : ℕ) =
      (triangularIndex i : ℤ) := by
  have h1 := two_mul_choose_two (n + 1)
  have h2 := two_mul_choose_two (n - i)
  have h3 := two_mul_choose_two (i + 1)
  unfold triangularIndex
  push_cast [Nat.cast_sub hi] at *
  linarith only [h1, h2, h3]

private theorem choose_exp_right (n i : ℕ) :
    (triangularIndex n : ℤ) + ((n + 1 + i).choose 2 : ℤ) + (-(n : ℤ)) * (n + 1 + i : ℕ) =
      (triangularIndex i : ℤ) := by
  have h1 := two_mul_choose_two (n + 1)
  have h2 := two_mul_choose_two (n + 1 + i)
  have h3 := two_mul_choose_two (i + 1)
  unfold triangularIndex
  push_cast at *
  linarith only [h1, h2, h3]

section Field

variable {K : Type*} [Field K] [CharP K 2]

private theorem one_add_eq_one_sub (x : K) : 1 + x = 1 - x := by
  rw [sub_eq_add_neg, CharTwo.neg_eq]

omit [CharP K 2] in
private theorem triangular_pow_eq_prod (q : K) (n : ℕ) :
    q ^ triangularIndex n = ∏ i ∈ Finset.range n, q ^ (i + 1) := by
  induction n with
  | zero => simp [triangularIndex]
  | succ n ih => rw [triangularIndex_succ, pow_add, ih, Finset.prod_range_succ]

private theorem eval_left_prod (q : K) (hq : q ≠ 0) (n : ℕ) :
    q ^ triangularIndex n * (∏ i ∈ Finset.range n, (1 + q ^ i * q ^ (-(n : ℤ)))) =
      qFactorial q n := by
  rw [triangular_pow_eq_prod, ← Finset.prod_range_reflect
    (fun i => (1 + q ^ i * q ^ (-(n : ℤ)))) n, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have hsub : (↑(n - 1 - i) : ℤ) + -(n : ℤ) = -(↑(i + 1) : ℤ) := by omega
  have ha : q ^ (n - 1 - i) * q ^ (-(n : ℤ)) = q ^ (-(↑(i + 1) : ℤ)) := by
    rw [← zpow_natCast, ← zpow_add₀ hq, hsub]
  rw [ha, mul_add, mul_one, ← zpow_natCast, ← zpow_add₀ hq, add_neg_cancel, zpow_zero,
    zpow_natCast, add_comm, one_add_eq_one_sub]

private theorem eval_right_prod (q : K) (hq : q ≠ 0) (n : ℕ) :
    (∏ i ∈ Finset.range n, (1 + q ^ (n + 1 + i) * q ^ (-(n : ℤ)))) = qFactorial q n := by
  apply Finset.prod_congr rfl
  intro i _
  rw [← zpow_natCast, ← zpow_add₀ hq,
    show (↑(n + 1 + i) : ℤ) + -(n : ℤ) = ↑(i + 1) by push_cast; ring,
    zpow_natCast, one_add_eq_one_sub]

private theorem eval_X_derivative_centered_product (q : K) (hq : q ≠ 0) (n : ℕ) :
    q ^ triangularIndex n * (X * (∏ i ∈ Finset.range (2 * n + 1),
      (1 + C (q ^ i) * X)).derivative).eval (q ^ (-(n : ℤ))) = qFactorial q n ^ 2 := by
  let a := q ^ (-(n : ℤ))
  have ha : a * q ^ n = 1 := by
    dsimp [a]
    rw [← zpow_natCast, ← zpow_add₀ hq, neg_add_cancel, zpow_zero]
  have hc : (1 + C (q ^ n) * X : K[X]).eval a = 0 := by
    rw [eval_add, eval_one, eval_mul, eval_C, eval_X, mul_comm (q ^ n), ha]
    exact CharTwo.add_self_eq_zero (1 : K)
  rw [show 2 * n + 1 = (n + 1) + n by omega, Finset.prod_range_add,
    Finset.prod_range_succ, derivative_mul, derivative_mul, eval_mul]
  change q ^ triangularIndex n * (X.eval a * Polynomial.eval a _) = _
  simp only [eval_X, eval_add, eval_mul, hc, zero_mul, mul_zero, zero_add, add_zero,
    derivative_add, derivative_one, derivative_C_mul_X, eval_C, eval_prod, eval_one]
  calc
    _ = (q ^ triangularIndex n * (∏ i ∈ Finset.range n, (1 + q ^ i * a))) *
          (a * q ^ n) * (∏ i ∈ Finset.range n, (1 + q ^ (n + 1 + i) * a)) := by ring
    _ = _ := by
      rw [ha, mul_one, eval_left_prod q hq n, eval_right_prod q hq n, pow_two]

omit [CharP K 2] in
private theorem gaussianCoefficient_symm {q : K} {n k : ℕ} (hk : k ≤ n)
    (hn : ∀ m, qFactorial q m ≠ 0) :
    gaussianCoefficient q n (n - k) = gaussianCoefficient q n k := by
  apply mul_right_cancel₀ (mul_ne_zero (hn k) (hn (n - k)))
  rw [gaussianCoefficient_mul_qFactorial q hk]
  simpa only [Nat.sub_sub_self hk, mul_comm (qFactorial q (n - k))] using
    gaussianCoefficient_mul_qFactorial q (Nat.sub_le n k)

omit [CharP K 2] in
private theorem coeff_X_mul_derivative (P : K[X]) (i : ℕ) :
    (X * P.derivative).coeff i = P.coeff i * i := by
  cases i with
  | zero => rw [coeff_X_mul_zero, Nat.cast_zero, mul_zero]
  | succ i => rw [coeff_X_mul, coeff_derivative, Nat.cast_succ]

/-- A finite characteristic-two form of the Jacobi cube identity. It is
obtained by differentiating the q-binomial polynomial at the zero `q⁻ⁿ`
and pairing its complementary coefficients. -/
theorem qFactorial_sq_eq_gaussian_triangular_sum (q : K) (hq : q ≠ 0)
    (hfactorial : ∀ m, qFactorial q m ≠ 0) (n : ℕ) :
    qFactorial q n ^ 2 = ∑ i ∈ Finset.range (n + 1),
      gaussianCoefficient q (2 * n + 1) (n - i) * q ^ triangularIndex i := by
  let P : K[X] := ∏ i ∈ Finset.range (2 * n + 1), (1 + C (q ^ i) * X)
  have hdeg : (X * P.derivative).natDegree < 2 * n + 2 := by
    apply Nat.lt_succ_of_le
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [coeff_X_mul_derivative]
    dsimp only [P]
    rw [coeff_prod_one_add_C_pow_mul_X, gaussianCoefficient_of_lt q hi, zero_mul, zero_mul]
  let t (k : ℕ) : K := (k : K) * gaussianCoefficient q (2 * n + 1) k *
    q ^ ((triangularIndex n : ℤ) + (k.choose 2 : ℤ) + (-(n : ℤ)) * k)
  have heval : q ^ triangularIndex n * (X * P.derivative).eval (q ^ (-(n : ℤ))) =
      ∑ k ∈ Finset.range (2 * n + 2), t k := by
    rw [eval_eq_sum_range' hdeg, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [coeff_X_mul_derivative]
    dsimp only [P]
    rw [coeff_prod_one_add_C_pow_mul_X]
    unfold t
    rw [zpow_add₀ hq, zpow_add₀ hq, zpow_natCast, zpow_natCast, zpow_mul, zpow_natCast]
    ring
  rw [← eval_X_derivative_centered_product q hq n]
  change q ^ triangularIndex n * (X * P.derivative).eval _ = _
  rw [heval, show 2 * n + 2 = (n + 1) + (n + 1) by omega, Finset.sum_range_add,
    ← Finset.sum_range_reflect t (n + 1), ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ n := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hi
  have hsym : gaussianCoefficient q (2 * n + 1) (n + 1 + i) =
      gaussianCoefficient q (2 * n + 1) (n - i) := by
    have h := gaussianCoefficient_symm (q := q) (n := 2 * n + 1) (k := n - i) (by omega)
      hfactorial
    simpa only [show 2 * n + 1 - (n - i) = n + 1 + i by omega] using h
  have hcast : (↑(n - i) : K) + (↑(n + 1 + i) : K) = 1 := by
    rw [← Nat.cast_add, show n - i + (n + 1 + i) = 2 * n + 1 by omega,
      Nat.cast_add, Nat.cast_mul, Nat.cast_one, CharP.cast_eq_zero (R := K) 2,
      zero_mul, zero_add]
  simp only [Nat.add_sub_cancel, t, choose_exp_left hi', choose_exp_right, zpow_natCast, hsym]
  calc
    _ = ((↑(n - i) : K) + (↑(n + 1 + i) : K)) *
        gaussianCoefficient q (2 * n + 1) (n - i) * q ^ triangularIndex i := by ring
    _ = _ := by rw [hcast, one_mul]

end Field

section FormalSeries

variable {R S : Type*} [CommRing R] [CommRing S]

@[simp] theorem map_qFactorial (f : R →+* S) (q : R) (n : ℕ) :
    f (qFactorial q n) = qFactorial (f q) n := by
  simp [qFactorial, map_prod]

@[simp] theorem map_gaussianCoefficient (f : R →+* S) (q : R) (n k : ℕ) :
    f (gaussianCoefficient q n k) = gaussianCoefficient (f q) n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [gaussianCoefficient]
  | succ n ih => cases k <;> simp [gaussianCoefficient, ih]

@[simp] theorem constantCoeff_qFactorial_X (n : ℕ) :
    (qFactorial (PowerSeries.X : PowerSeries R) n).constantCoeff = 1 := by
  induction n with
  | zero => simp
  | succ n ih => simp [qFactorial_succ, ih]

private theorem qFactorial_sq_eq_triangular_sum_PS (n : ℕ) :
    let q : PowerSeries (ZMod 2) := PowerSeries.X
    qFactorial q n ^ 2 = ∑ i ∈ Finset.range (n + 1),
      gaussianCoefficient q (2 * n + 1) (n - i) * q ^ triangularIndex i := by
  let F := HahnSeries.ofPowerSeries ℤ (ZMod 2)
  let q : PowerSeries (ZMod 2) := PowerSeries.X
  have hF : Function.Injective F := HahnSeries.ofPowerSeries_injective
  let C0 : ZMod 2 →+* LaurentSeries (ZMod 2) := HahnSeries.C
  let : CharP (LaurentSeries (ZMod 2)) 2 := (C0.charP_iff_charP 2).mp inferInstance
  have hq : F q ≠ 0 := hF.ne PowerSeries.X_ne_zero |>.trans_eq (map_zero F)
  have hfactor (m : ℕ) : qFactorial (F q) m ≠ 0 := by
    rw [← map_qFactorial]
    intro he
    have hz := hF (he.trans (map_zero F).symm)
    have hc := congrArg (PowerSeries.constantCoeff (R := ZMod 2)) hz
    change (qFactorial (PowerSeries.X : PowerSeries (ZMod 2)) m).constantCoeff =
      (0 : PowerSeries (ZMod 2)).constantCoeff at hc
    rw [constantCoeff_qFactorial_X, map_zero] at hc
    exact one_ne_zero hc
  dsimp only
  apply hF
  simpa only [map_pow, map_mul, map_sum, map_qFactorial, map_gaussianCoefficient] using
    qFactorial_sq_eq_gaussian_triangular_sum (F q) hq hfactor n

private theorem mk_pow_eq_iff {m : ℕ} {f g : PowerSeries R} :
    Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries R) ^ m}) f =
      Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries R) ^ m}) g ↔
        ∀ j < m, f.coeff j = g.coeff j := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
  simp only [map_sub, sub_eq_zero]

private theorem eventually_qFactorial_coeff_eq (m : ℕ) :
    ∀ᶠ n in Filter.atTop, ∀ j < m,
      (qFactorial (PowerSeries.X : PowerSeries R) n).coeff j = (etaProduct R).coeff j := by
  induction m with
  | zero => exact Filter.Eventually.of_forall fun _ j hj ↦ (Nat.not_lt_zero j hj).elim
  | succ m ih =>
    have hm := Filter.tendsto_finset_range.eventually (coeff_etaProduct_eventually_eq R m)
    filter_upwards [ih, hm] with _ hsmall htop j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj | rfl
    · exact hsmall j hj
    · exact htop

theorem self_le_triangularIndex (i : ℕ) : i ≤ triangularIndex i := by
  cases i with
  | zero => omega
  | succ i => rw [triangularIndex_succ]; omega

theorem strictMono_triangularIndex : StrictMono triangularIndex :=
  strictMono_nat_of_lt_succ fun i ↦ by rw [triangularIndex_succ]; omega

open Classical in
/-- The power series whose coefficient is one exactly at triangular indices. -/
noncomputable def triangularTheta : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun j ↦ if ∃ i, triangularIndex i = j then 1 else 0

open Classical in
@[simp] theorem coeff_triangularTheta (j : ℕ) :
    triangularTheta.coeff j = if ∃ i, triangularIndex i = j then 1 else 0 := by
  simp [triangularTheta]

open Classical in
private theorem coeff_triangular_sum_at (m : ℕ) :
    (PowerSeries.coeff m) (∑ i ∈ Finset.range (m + 1),
      (PowerSeries.X : PowerSeries (ZMod 2)) ^ triangularIndex i) = triangularTheta.coeff m := by
  simp only [map_sum, PowerSeries.coeff_X_pow, coeff_triangularTheta]
  split_ifs with h
  · obtain ⟨i, rfl⟩ := h
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hne
      exact ite_eq_right fun he ↦ hne (strictMono_triangularIndex.injective he.symm)
    · exact fun h ↦ (h (Finset.mem_range.mpr (Nat.lt_succ_of_le (self_le_triangularIndex i)))).elim
  · apply Finset.sum_eq_zero
    intro i _
    exact ite_eq_right fun he ↦ h ⟨i, he.symm⟩

/-- Jacobi's cube identity in characteristic two, proved by stabilizing the
coefficients of the differentiated finite q-binomial identity. -/
theorem etaProduct_cube_zmod_two : (etaProduct (ZMod 2)) ^ 3 = triangularTheta := by
  ext m
  let q : PowerSeries (ZMod 2) := PowerSeries.X
  let Q := Ideal.Quotient.mk (Ideal.span {q ^ (m + 1)})
  let p := etaProduct (ZMod 2)
  have hqF : ∃ N, ∀ k ≥ N, Q (qFactorial q k) = Q p := by
    have he := eventually_qFactorial_coeff_eq (R := ZMod 2) (m + 1)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp he
    exact ⟨N, fun k hk ↦ mk_pow_eq_iff.mpr (hN k hk)⟩
  obtain ⟨N, hN⟩ := hqF
  let n := N + m
  let G (i : ℕ) := gaussianCoefficient q (2 * n + 1) (n - i)
  have hnp : Q (qFactorial q n) = Q p := hN _ (by dsimp [n]; omega)
  have hunit : Q p * Q (p.invOfUnit 1) = 1 := by
    rw [← map_mul, PowerSeries.mul_invOfUnit _ _ (by simp [p]), map_one]
  have hG (i : ℕ) (hi : i ≤ m) : Q (G i) * Q p = 1 := by
    have hk : n - i ≤ 2 * n + 1 := by omega
    have hg := congrArg Q (gaussianCoefficient_mul_qFactorial q hk)
    have h1 : Q (qFactorial q (n - i)) = Q p := hN _ (by dsimp [n]; omega)
    have h2 : Q (qFactorial q (2 * n + 1 - (n - i))) = Q p := hN _ (by dsimp [n]; omega)
    have h3 : Q (qFactorial q (2 * n + 1)) = Q p := hN _ (by dsimp [n]; omega)
    change Q (G i * (qFactorial q (n - i) * qFactorial q (2 * n + 1 - (n - i)))) = _ at hg
    simp only [map_mul, h1, h2, h3] at hg
    calc
      _ = Q (G i) * (Q p * Q p) * Q (p.invOfUnit 1) := by
        rw [mul_assoc, mul_assoc (Q p), hunit, mul_one]
      _ = 1 := by rw [hg, hunit]
  have htail (i : ℕ) (hi : m < i) : Q (q ^ triangularIndex i) = 0 := by
    apply (Ideal.Quotient.eq_zero_iff_dvd _ _).mpr
    exact pow_dvd_pow q ((Nat.succ_le_of_lt hi).trans (self_le_triangularIndex i))
  have he := congrArg Q (qFactorial_sq_eq_triangular_sum_PS n)
  change Q (qFactorial q n ^ 2) = Q (∑ i ∈ Finset.range (n + 1), G i * q ^ triangularIndex i) at he
  rw [map_pow, hnp, map_sum] at he
  simp only [map_mul] at he
  have hseries : Q (p ^ 3) = Q (∑ i ∈ Finset.range (m + 1), q ^ triangularIndex i) := by
    rw [show p ^ 3 = p ^ 2 * p by rw [pow_succ], map_mul, map_pow, he,
      Finset.sum_mul, map_sum]
    have hs : Finset.range (m + 1) ⊆ Finset.range (n + 1) := Finset.range_mono (by dsimp [n]; omega)
    rw [← Finset.sum_subset hs]
    · apply Finset.sum_congr rfl
      intro i hi
      rw [mul_right_comm, hG i (by simpa using hi), one_mul]
    · intro i _ hi
      rw [htail i (by simpa using hi), mul_zero, zero_mul]
  refine (mk_pow_eq_iff.mp hseries m (by omega)).trans ?_
  exact coeff_triangular_sum_at m

end FormalSeries

theorem pow_eight_eq_expand (f : PowerSeries (ZMod 2)) :
    f ^ 8 = f.expand 8 (by decide) := by
  have hf : iterateFrobenius (ZMod 2) 2 3 = RingHom.id _ := by
    ext a
    exact (by decide : ∀ x : ZMod 2, x ^ 8 = x) a
  have h := PowerSeries.map_iterateFrobenius_expand 2 (by decide) f 3
  rw [hf, congrFun PowerSeries.map_id] at h
  exact h.symm

theorem odd_sq_triangular (i : ℕ) :
    (2 * i + 1) ^ 2 = 8 * triangularIndex i + 1 := by
  have h := two_mul_choose_two (i + 1)
  have hz : ((2 : ℤ) * (i : ℤ) + 1) ^ 2 = 8 * (triangularIndex i : ℤ) + 1 := by
    unfold triangularIndex
    push_cast at h
    linarith only [h]
  exact_mod_cast hz

private theorem odd_isSquare_succ_iff (m : ℕ) :
    Odd (m + 1) ∧ IsSquare (m + 1) ↔ ∃ i, m = 8 * triangularIndex i := by
  constructor
  · rintro ⟨hodd, r, hr⟩
    have hro : Odd r := by rw [hr, Nat.odd_mul] at hodd; exact hodd.1
    obtain ⟨i, hi⟩ := hro
    refine ⟨i, ?_⟩
    have hsq := odd_sq_triangular i
    have hi' : r = 2 * i + 1 := by omega
    rw [hi', ← pow_two, hsq] at hr
    omega
  · rintro ⟨i, rfl⟩
    rw [← odd_sq_triangular, pow_two]
    exact ⟨Nat.odd_mul.mpr ⟨⟨i, rfl⟩, ⟨i, rfl⟩⟩, ⟨2 * i + 1, rfl⟩⟩

open Classical in
private theorem coeff_X_mul_expand_triangularTheta (m : ℕ) :
    (PowerSeries.X * triangularTheta.expand 8 (by decide)).coeff (m + 1) =
      oddSquareTheta.coeff (m + 1) := by
  have hc := PowerSeries.coeff_X_pow_mul (triangularTheta.expand 8 (by decide)) 1 m
  rw [pow_one] at hc
  have hif : (if Odd (m + 1) ∧ IsSquare (m + 1) then (1 : ZMod 2) else 0) =
      (if ∃ i, m = 8 * triangularIndex i then 1 else 0) :=
    ite_congr (propext (odd_isSquare_succ_iff m)) (fun _ ↦ rfl) (fun _ ↦ rfl)
  rw [hc, coeff_oddSquareTheta, hif, PowerSeries.coeff_expand]
  by_cases h8 : 8 ∣ m
  · rw [ite_eq_left h8, coeff_triangularTheta]
    have hiff : (∃ i, triangularIndex i = m / 8) ↔ (∃ i, m = 8 * triangularIndex i) := by
      constructor
      · rintro ⟨i, hi⟩
        exact ⟨i, by rw [hi, Nat.mul_div_cancel' h8]⟩
      · rintro ⟨i, hi⟩
        exact ⟨i, by rw [hi, Nat.mul_div_cancel_left _ (by decide)]⟩
    exact ite_congr (propext hiff) (fun _ ↦ rfl) (fun _ ↦ rfl)
  · have hn : ¬ ∃ i, m = 8 * triangularIndex i := by
      rintro ⟨i, hi⟩
      exact h8 ⟨triangularIndex i, hi⟩
    rw [ite_eq_right h8, ite_eq_right hn]

/-- The reduction of the formal eta discriminant is supported exactly at
positive odd squares, each with coefficient one. -/
theorem oddSquareTheta_eq_X_mul_etaProduct_pow_twentyfour :
    oddSquareTheta = PowerSeries.X * (etaProduct (ZMod 2)) ^ 24 := by
  rw [show (24 : ℕ) = 3 * 8 by decide, pow_mul, etaProduct_cube_zmod_two, pow_eight_eq_expand]
  ext m
  cases m with
  | zero =>
    rw [coeff_oddSquareTheta, congrFun PowerSeries.coeff_zero_eq_constantCoeff]
    simp
  | succ m => exact (coeff_X_mul_expand_triangularTheta m).symm

end NewmanParity
