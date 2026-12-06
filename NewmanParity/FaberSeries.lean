module

public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.Ring

/-!
# Generating series for Faber polynomials

Write the polar series as `q⁻¹ A(q)`, where `A` has constant coefficient one.
The generating function at `x` is `(A - q A') / (A - q x)`. The denominator is
inverted as a power series, so this construction works over the integers.
-/

public section

namespace NewmanParity

open PowerSeries

section CommRing

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The normalized factor `q (q⁻¹ A(q) - x)`. -/
@[expose] noncomputable def faberFactor (A : PowerSeries R) (x : R) : PowerSeries R :=
  A - C x * X

@[simp] theorem constantCoeff_faberFactor (A : PowerSeries R) (x : R) :
    (faberFactor A x).constantCoeff = A.constantCoeff := by
  simp [faberFactor]

/-- The series `(A - q A')/(A - q x)`, with division by a series of constant term one. -/
@[expose] noncomputable def faberSeries (A : PowerSeries R) (x : R) : PowerSeries R :=
  (A - X * d⁄dX A) * (faberFactor A x).invOfUnit 1

/-- The generating polynomial in the value variable at degree `n`. -/
noncomputable def faberPolynomial (A : PowerSeries R) (n : ℕ) : Polynomial R :=
  (faberSeries (PowerSeries.map Polynomial.C A) Polynomial.X).coeff n

private theorem map_derivative_series (f : R →+* S) (A : PowerSeries R) :
    PowerSeries.map f (d⁄dX A) = d⁄dX (PowerSeries.map f A) := by
  ext n
  simp only [coeff_map, coeff_derivative, map_mul, map_add, map_one, map_natCast]

private theorem constantCoeff_map_series (f : R →+* S) (A : PowerSeries R) :
    (PowerSeries.map f A).constantCoeff = f A.constantCoeff := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply]

private theorem map_invOfUnit_one_series (f : R →+* S) (A : PowerSeries R)
    (hA : A.constantCoeff = 1) :
    PowerSeries.map f (A.invOfUnit 1) = (PowerSeries.map f A).invOfUnit 1 := by
  have h : (PowerSeries.map f A).constantCoeff = 1 := by
    rw [constantCoeff_map_series, hA, map_one]
  symm
  calc
    _ = (PowerSeries.map f (A.invOfUnit 1) * PowerSeries.map f A) *
        (PowerSeries.map f A).invOfUnit 1 := by
      rw [← map_mul, invOfUnit_mul _ _ hA, map_one, one_mul]
    _ = _ := by rw [mul_assoc, mul_invOfUnit _ _ h, mul_one]

private theorem map_faberFactor (f : R →+* S) (A : PowerSeries R) (x : R) :
    PowerSeries.map f (faberFactor A x) = faberFactor (PowerSeries.map f A) (f x) := by
  simp [faberFactor]

private theorem map_faberSeries (f : R →+* S) (A : PowerSeries R) (x : R)
    (hA : A.constantCoeff = 1) :
    PowerSeries.map f (faberSeries A x) = faberSeries (PowerSeries.map f A) (f x) := by
  simp only [faberSeries, map_mul, map_sub, PowerSeries.map_X, map_derivative_series,
    map_invOfUnit_one_series f _ ((constantCoeff_faberFactor A x).trans hA), map_faberFactor]

theorem coeff_faberSeries_eval₂ (f : R →+* S) (A : PowerSeries R)
    (hA : A.constantCoeff = 1) (x : S) (n : ℕ) :
    (faberSeries (PowerSeries.map f A) x).coeff n = (faberPolynomial A n).eval₂ f x := by
  let g : Polynomial R →+* S := Polynomial.eval₂RingHom f x
  have hg : g.comp Polynomial.C = f := by ext r; simp [g]
  have hc : (PowerSeries.map Polynomial.C A).constantCoeff = 1 := by
    rw [constantCoeff_map_series, hA, map_one]
  have h := map_faberSeries g (PowerSeries.map Polynomial.C A) Polynomial.X hc
  have hm : PowerSeries.map g (PowerSeries.map Polynomial.C A) = PowerSeries.map f A := by
    ext i
    rw [coeff_map, coeff_map, coeff_map, ← RingHom.comp_apply, hg]
  rw [hm] at h
  simpa [g, faberPolynomial, coeff_map] using (congrArg (PowerSeries.coeff n) h).symm

theorem coeff_faberSeries (A : PowerSeries R) (hA : A.constantCoeff = 1) (x : R) (n : ℕ) :
    (faberSeries A x).coeff n = (faberPolynomial A n).eval x := by
  have hm : PowerSeries.map (RingHom.id R) A = A := by ext i; simp
  simpa [hm, Polynomial.eval₂_id] using coeff_faberSeries_eval₂ (RingHom.id R) A hA x n

@[simp] theorem faberPolynomial_zero (A : PowerSeries R) (hA : A.constantCoeff = 1) :
    faberPolynomial A 0 = 1 := by
  rw [faberPolynomial, coeff_zero_eq_constantCoeff_apply]
  simp [faberSeries, constantCoeff_map_series, hA]

/-- The coefficient recurrence for the integral Faber construction. -/
theorem faberPolynomial_succ (A : PowerSeries R) (hA : A.constantCoeff = 1) (n : ℕ) :
    faberPolynomial A (n + 1) = Polynomial.X * faberPolynomial A n +
      (Polynomial.C ((A - X * d⁄dX A).coeff (n + 1)) -
        ∑ i ∈ Finset.range (n + 1),
          Polynomial.C (A.coeff (i + 1)) * faberPolynomial A (n - i)) := by
  let U := PowerSeries.map Polynomial.C A
  let F := faberSeries U Polynomial.X
  have hU : U.constantCoeff = 1 := by
    simp [U, constantCoeff_map_series, hA]
  have hF : faberFactor U Polynomial.X * F = U - X * d⁄dX U := by
    dsimp only [F, faberSeries]
    rw [mul_left_comm, mul_invOfUnit _ _ ((constantCoeff_faberFactor U _).trans hU), mul_one]
  have hh := congrArg (PowerSeries.coeff (n + 1)) hF
  have hCX : coeff (n + 1) ((C Polynomial.X * X) * F) = Polynomial.X * coeff n F := by
    rw [mul_assoc, coeff_C_mul, ← pow_one (X : PowerSeries (Polynomial R)), coeff_X_pow_mul]
  have hN : U - X * d⁄dX U = PowerSeries.map Polynomial.C (A - X * d⁄dX A) := by
    simp [U, map_derivative_series]
  simp only [faberFactor, sub_mul, map_sub, hCX, hN, coeff_map] at hh
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i U * coeff j F),
    Finset.sum_range_succ', Nat.sub_zero, coeff_zero_eq_constantCoeff_apply, hU, one_mul] at hh
  simp only [Nat.add_sub_add_right, U, coeff_map] at hh
  change coeff (n + 1) F = Polynomial.X * coeff n F +
    (Polynomial.C ((A - X * d⁄dX A).coeff (n + 1)) -
      ∑ i ∈ Finset.range (n + 1), Polynomial.C (A.coeff (i + 1)) * coeff (n - i) F)
  rw [map_sub, map_sub, ← hh]
  abel

/-- The Faber polynomial is monic and its degree is its index. -/
theorem faberPolynomial_monic_natDegree [Nontrivial R] (A : PowerSeries R)
    (hA : A.constantCoeff = 1) (n : ℕ) :
    (faberPolynomial A n).Monic ∧ (faberPolynomial A n).natDegree = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [faberPolynomial_zero A hA]
    | succ n =>
      obtain ⟨hm, hd⟩ := ih n (Nat.lt_succ_self n)
      rw [faberPolynomial_succ A hA n]
      let P := Polynomial.X * faberPolynomial A n
      let H := Polynomial.C ((A - X * d⁄dX A).coeff (n + 1)) -
        ∑ i ∈ Finset.range (n + 1), Polynomial.C (A.coeff (i + 1)) * faberPolynomial A (n - i)
      change (P + H).Monic ∧ (P + H).natDegree = n + 1
      have hp : P.Monic := Polynomial.monic_X.mul hm
      have hpd : P.natDegree = n + 1 := by
        simpa [P, hd, add_comm] using Polynomial.natDegree_X_mul hm.ne_zero
      have hH : H.natDegree ≤ n := by
        dsimp only [H]
        apply (Polynomial.natDegree_sub_le _ _).trans
        rw [Polynomial.natDegree_C, max_eq_right (Nat.zero_le _)]
        apply Polynomial.natDegree_sum_le_of_forall_le
        intro i hi
        refine Polynomial.natDegree_mul_le.trans ?_
        rw [Polynomial.natDegree_C, zero_add, (ih (n - i) (by omega)).2]
        exact Nat.sub_le _ _
      have hle : (P + H).natDegree ≤ n + 1 :=
        (Polynomial.natDegree_add_le _ _).trans (max_le hpd.le (hH.trans (Nat.le_succ _)))
      have hc : (P + H).coeff (n + 1) = 1 := by
        rw [Polynomial.coeff_add, ← hpd, Polynomial.coeff_natDegree, hp.leadingCoeff,
          hpd, Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hH), add_zero]
      have hdeg : (P + H).natDegree = n + 1 :=
        le_antisymm hle (Polynomial.le_natDegree_of_ne_zero (hc.trans_ne one_ne_zero))
      exact ⟨by rw [Polynomial.Monic, ← Polynomial.coeff_natDegree, hdeg, hc], hdeg⟩

/-- `q A'/A` for a series with constant coefficient one. -/
@[expose] noncomputable def regularLogDerivative (A : PowerSeries R) : PowerSeries R :=
  X * d⁄dX A * A.invOfUnit 1

/-- Coefficient maps commute with the logarithmic derivative of a
unit-normalized power series. -/
theorem map_regularLogDerivative (f : R →+* S) (A : PowerSeries R)
    (hA : A.constantCoeff = 1) :
    PowerSeries.map f (regularLogDerivative A) = regularLogDerivative (PowerSeries.map f A) := by
  simp only [regularLogDerivative, map_mul, PowerSeries.map_X, map_derivative_series,
    map_invOfUnit_one_series f A hA]

private theorem regularLogDerivative_mul (A B : PowerSeries R)
    (hA : A.constantCoeff = 1) (hB : B.constantCoeff = 1) :
    regularLogDerivative (A * B) = regularLogDerivative A + regularLogDerivative B := by
  have hc : (A * B).constantCoeff = 1 := by rw [map_mul, hA, hB, mul_one]
  have hinv : (A * B).invOfUnit 1 = A.invOfUnit 1 * B.invOfUnit 1 := by
    calc
      _ = (A * B).invOfUnit 1 * ((A * A.invOfUnit 1) * (B * B.invOfUnit 1)) := by
        rw [mul_invOfUnit _ _ hA, mul_invOfUnit _ _ hB, mul_one, mul_one]
      _ = ((A * B).invOfUnit 1 * (A * B)) * (A.invOfUnit 1 * B.invOfUnit 1) := by ac_rfl
      _ = _ := by rw [invOfUnit_mul _ _ hc, one_mul]
  rw [regularLogDerivative, Derivation.leibniz, hinv]
  simp only [smul_eq_mul, mul_add, add_mul]
  unfold regularLogDerivative
  calc
    _ = (A * A.invOfUnit 1) * (X * d⁄dX B * B.invOfUnit 1) +
        (B * B.invOfUnit 1) * (X * d⁄dX A * A.invOfUnit 1) := by ac_rfl
    _ = _ := by rw [mul_invOfUnit _ _ hA, mul_invOfUnit _ _ hB, one_mul, one_mul, add_comm]

private theorem faberSeries_eq (A : PowerSeries R) (hA : A.constantCoeff = 1) (x : R) :
    faberSeries A x = 1 - regularLogDerivative (faberFactor A x) := by
  have hf : faberFactor A x * (faberFactor A x).invOfUnit 1 = 1 :=
    mul_invOfUnit _ _ ((constantCoeff_faberFactor A x).trans hA)
  nth_rw 1 [← hf]
  simp only [faberSeries, regularLogDerivative, faberFactor, map_sub, Derivation.leibniz,
    derivative_C, derivative_X, smul_eq_mul, mul_zero, mul_one, add_zero]
  ring

private theorem regularLogDerivative_prod {ι : Type*} (s : Finset ι) (B : ι → PowerSeries R)
    (h : ∀ i ∈ s, (B i).constantCoeff = 1) :
    regularLogDerivative (∏ i ∈ s, B i) = ∑ i ∈ s, regularLogDerivative (B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [regularLogDerivative]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, regularLogDerivative_mul,
      ih (fun i hi => h i (Finset.mem_insert_of_mem hi))]
    · exact h a (Finset.mem_insert_self _ _)
    · rw [map_prod]
      exact Finset.prod_eq_one fun i hi => h i (Finset.mem_insert_of_mem hi)

/-- Summing the generating series over a finite root multiset gives the degree term minus
  the regular Euler logarithmic derivative of the normalized product. Indexing the roots by a
  finite set keeps multiplicities even when values coincide. -/
theorem sum_faberSeries {ι : Type*} (s : Finset ι) (v : ι → R) (A : PowerSeries R)
    (hA : A.constantCoeff = 1) :
    (∑ i ∈ s, faberSeries A (v i)) =
      (s.card : PowerSeries R) - regularLogDerivative (∏ i ∈ s, faberFactor A (v i)) := by
  rw [regularLogDerivative_prod _ _ (fun i _ => (constantCoeff_faberFactor A (v i)).trans hA)]
  simp only [faberSeries_eq A hA, Finset.sum_sub_distrib, Finset.sum_const, nsmul_one]

open scoped LaurentSeries

private noncomputable def shiftedSeries (A : PowerSeries R) (k : ℕ) : PowerSeries R :=
  PowerSeries.mk fun n => A.coeff (n + k)

private theorem shiftedSeries_zero (A : PowerSeries R) : shiftedSeries A 0 = A := by
  ext n
  simp [shiftedSeries]

private theorem shiftedSeries_eq (A : PowerSeries R) (k : ℕ) :
    shiftedSeries A k = C (A.coeff k) + X * shiftedSeries A (k + 1) := by
  ext n
  cases n with
  | zero =>
    simp only [map_add, coeff_C, ite_true, coeff_zero_eq_constantCoeff_apply, map_mul,
      constantCoeff_X, zero_mul, add_zero]
    rw [← coeff_zero_eq_constantCoeff_apply, shiftedSeries, coeff_mk, Nat.zero_add]
  | succ n =>
    rw [map_add, ← pow_one (X : PowerSeries R), coeff_X_pow_mul]
    simp [shiftedSeries, Nat.succ_add, Nat.add_assoc]

private noncomputable def dividedDifference (A : PowerSeries R) : PowerSeries (PowerSeries R) :=
  PowerSeries.mk fun n => if n = 0 then 1 else - X * shiftedSeries A (n + 1)

private noncomputable abbrev poleMonomial : LaurentSeries R := HahnSeries.single (-1) 1

private theorem pole_mul_ofPowerSeries_X :
    (poleMonomial : LaurentSeries R) * ((X : PowerSeries R) : LaurentSeries R) = 1 := by
  rw [HahnSeries.ofPowerSeries_X, HahnSeries.single_mul_single]
  simp [HahnSeries.single_zero_one]

private theorem constantCoeff_ofPowerSeries (x : R) :
    ((C x : PowerSeries R) : LaurentSeries R) = HahnSeries.C x := HahnSeries.ofPowerSeries_C x

private theorem pole_mul_shiftedSeries (A : PowerSeries R) (k : ℕ) :
    (poleMonomial : LaurentSeries R) * (shiftedSeries A k : LaurentSeries R) =
      poleMonomial * HahnSeries.C (A.coeff k) + (shiftedSeries A (k + 1) : LaurentSeries R) := by
  nth_rw 1 [shiftedSeries_eq A k]
  rw [PowerSeries.coe_add, PowerSeries.coe_mul, constantCoeff_ofPowerSeries, mul_add,
    ← mul_assoc, pole_mul_ofPowerSeries_X, one_mul]

private theorem dividedDifference_factorization (A : PowerSeries R)
    (hA : A.constantCoeff = 1) :
    faberFactor (PowerSeries.map HahnSeries.C A) (poleMonomial * (A : LaurentSeries R)) =
      faberFactor 1 poleMonomial *
        PowerSeries.map (HahnSeries.ofPowerSeries ℤ R) (dividedDifference A) := by
  have h (k : ℕ) := pole_mul_shiftedSeries A k
  have hz := h 0
  rw [shiftedSeries_zero, coeff_zero_eq_constantCoeff_apply, hA, map_one, mul_one] at hz
  apply PowerSeries.ext
  intro n
  simp only [faberFactor, sub_mul, one_mul, map_sub, coeff_map, mul_assoc, coeff_C_mul]
  have hx := coeff_X_pow_mul' (PowerSeries.map (HahnSeries.ofPowerSeries ℤ R)
    (dividedDifference A)) 1 n
  rw [pow_one] at hx
  rw [hx, coeff_map, coeff_X]
  cases n with
  | zero => simp [dividedDifference, coeff_zero_eq_constantCoeff_apply, hA]
  | succ n =>
    cases n with
    | zero =>
      suffices HahnSeries.C (A.coeff 1) - poleMonomial * (A : LaurentSeries R) =
          -(HahnSeries.single 1 1 * (shiftedSeries A 2 : LaurentSeries R)) - poleMonomial by
        simpa [dividedDifference, PowerSeries.coe_mul] using this
      rw [hz]
      have hs := congrArg (HahnSeries.ofPowerSeries ℤ R) (shiftedSeries_eq A 1)
      simp only [map_add, map_mul, HahnSeries.ofPowerSeries_C, HahnSeries.ofPowerSeries_X] at hs
      rw [hs]
      abel
    | succ n =>
      suffices HahnSeries.C (A.coeff (n + 2)) =
          -(((X : PowerSeries R) : LaurentSeries R) * (shiftedSeries A (n + 3) : LaurentSeries R)) +
            poleMonomial * (((X : PowerSeries R) : LaurentSeries R) *
              (shiftedSeries A (n + 2) : LaurentSeries R)) by
        simpa [dividedDifference, PowerSeries.coe_mul] using this
      rw [← mul_assoc, pole_mul_ofPowerSeries_X, one_mul, shiftedSeries_eq A (n + 2),
        PowerSeries.coe_add, PowerSeries.coe_mul, constantCoeff_ofPowerSeries]
      abel

private theorem faberPolynomial_one (n : ℕ) :
    faberPolynomial (1 : PowerSeries R) n = Polynomial.X ^ n := by
  induction n with
  | zero => rw [pow_zero, faberPolynomial_zero _ (by simp)]
  | succ n ih =>
    rw [faberPolynomial_succ 1 (by simp), ih, pow_succ']
    simp [coeff_one]

private theorem constCoeff_dividedDifference (A : PowerSeries R) :
    (dividedDifference A).constantCoeff = 1 := by
  simp [← coeff_zero_eq_constantCoeff_apply, dividedDifference, -coeff_zero_eq_constantCoeff]

private theorem map_constCoeff_dividedDifference (A : PowerSeries R) :
    PowerSeries.map (constantCoeff (R := R)) (dividedDifference A) = 1 := by
  ext n
  cases n <;> simp [dividedDifference]

/-- At the polar series `q⁻¹ A(q)`, the value of the `n`th Faber polynomial is
`q⁻ⁿ` plus a power series with zero constant coefficient. -/
theorem eval₂_faberPolynomial_polar (A : PowerSeries R) (hA : A.constantCoeff = 1) (n : ℕ) :
    ∃ B : PowerSeries R, B.constantCoeff = 0 ∧
      (faberPolynomial A n).eval₂ HahnSeries.C
        (HahnSeries.single (-1 : ℤ) 1 * (A : LaurentSeries R)) =
        (HahnSeries.single (-1 : ℤ) 1 : LaurentSeries R) ^ n + (B : LaurentSeries R) := by
  let D := dividedDifference A
  let j : LaurentSeries R := poleMonomial * (A : LaurentSeries R)
  let f := HahnSeries.ofPowerSeries ℤ R
  have hD : D.constantCoeff = 1 := constCoeff_dividedDifference A
  have hJ : (PowerSeries.map (HahnSeries.C (Γ := ℤ)) A).constantCoeff = (1 : LaurentSeries R) := by
    simp [constantCoeff_map_series, hA]
  have hmD : (PowerSeries.map f D).constantCoeff = 1 := by
    simp [constantCoeff_map_series, hD]
  have hs : faberSeries (PowerSeries.map HahnSeries.C A) j =
      faberSeries 1 poleMonomial - PowerSeries.map f (regularLogDerivative D) := by
    rw [faberSeries_eq _ hJ, dividedDifference_factorization A hA,
      regularLogDerivative_mul _ _ (by simp) hmD, ← map_regularLogDerivative f D hD,
      faberSeries_eq 1 (by simp), sub_add_eq_sub_sub]
  have hzero : PowerSeries.map (constantCoeff (R := R)) (regularLogDerivative D) = 0 := by
    rw [map_regularLogDerivative _ D hD, map_constCoeff_dividedDifference A]
    simp [regularLogDerivative]
  refine ⟨- (regularLogDerivative D).coeff n, ?_, ?_⟩
  · have h := congrArg (PowerSeries.coeff n) hzero
    rw [coeff_map, map_zero] at h
    rw [map_neg, h, neg_zero]
  · change (faberPolynomial A n).eval₂ HahnSeries.C j =
      poleMonomial ^ n + f (- (regularLogDerivative D).coeff n)
    rw [← coeff_faberSeries_eval₂ (HahnSeries.C (Γ := ℤ)) A hA j n, hs, map_sub, coeff_map,
      coeff_faberSeries 1 (by simp), faberPolynomial_one, Polynomial.eval_pow,
      Polynomial.eval_X, map_neg, sub_eq_add_neg]

end CommRing

end NewmanParity
