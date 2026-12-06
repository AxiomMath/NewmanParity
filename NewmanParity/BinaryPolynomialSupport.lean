import NewmanParity.PolynomialConstruction
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Executable binary polynomial arithmetic

A polynomial over `ZMod 2` can be represented by the finite set of
its nonzero exponents. Symmetric difference adds the polynomials and
translation of the exponents multiplies by a power of `X`.
-/

open scoped BigOperators

namespace NewmanParity.BinaryPolynomialSupport

open Polynomial

/-- The polynomial with coefficient one at precisely the given exponents. -/
noncomputable def toPolynomial (s : Finset ℕ) : (ZMod 2)[X] :=
  ∑ i ∈ s, monomial i 1

@[simp] theorem coeff_toPolynomial (s : Finset ℕ) (i : ℕ) :
    (toPolynomial s).coeff i = if i ∈ s then 1 else 0 := by
  classical
  rw [toPolynomial, finsetSum_coeff]
  rw [show (∑ x ∈ s, (monomial x (1 : ZMod 2)).coeff i) =
      ∑ x ∈ s, if x = i then 1 else 0 by
    exact Finset.sum_congr rfl fun _ _ ↦ coeff_monomial_apply]
  simp

@[simp] theorem toPolynomial_empty : toPolynomial ∅ = 0 := by simp [toPolynomial]

@[simp] theorem support_toPolynomial (s : Finset ℕ) : (toPolynomial s).support = s := by
  ext i
  rw [mem_support_iff, coeff_toPolynomial]
  split <;> simp_all

theorem toPolynomial_injective : Function.Injective toPolynomial := by
  intro s t h
  simpa only [support_toPolynomial] using congrArg Polynomial.support h

/-- Addition in the finite support representation. -/
def add (s t : Finset ℕ) : Finset ℕ := (s \ t) ∪ (t \ s)

@[simp] theorem toPolynomial_add (s t : Finset ℕ) :
    toPolynomial (add s t) = toPolynomial s + toPolynomial t := by
  ext i
  rw [coeff_add]
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;>
    simp [add, hs, ht, CharTwo.add_self_eq_zero]

/-- Multiplication by `X^k` in the finite support representation. -/
def shift (k : ℕ) (s : Finset ℕ) : Finset ℕ :=
  s.map ⟨(k + ·), fun _ _ h ↦ Nat.add_left_cancel h⟩

@[simp] theorem toPolynomial_shift (k : ℕ) (s : Finset ℕ) :
    toPolynomial (shift k s) = X ^ k * toPolynomial s := by
  simp only [toPolynomial, shift, Finset.sum_map, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change monomial (k + i) 1 = _
  simp only [← C_mul_X_pow_eq_monomial, map_one, one_mul, pow_add]

/-- Reflection in the prescribed reciprocal width, with larger exponents untouched. -/
def reflect (w : ℕ) (s : Finset ℕ) : Finset ℕ := s.map (revAt w)

@[simp] theorem toPolynomial_reflect (w : ℕ) (s : Finset ℕ) :
    toPolynomial (reflect w s) = (toPolynomial s).reflect w := by
  ext i
  rw [coeff_toPolynomial, coeff_reflect, coeff_toPolynomial]
  have h : i ∈ reflect w s ↔ revAt w i ∈ s := by
    change i ∈ s.map (revAt w) ↔ _
    rw [Finset.mem_map]
    constructor
    · rintro ⟨j, hj, rfl⟩
      simpa only [revAt_invol] using hj
    · intro hi
      exact ⟨revAt w i, hi, revAt_invol⟩
  simp only [h]

/-- Largest exponent, with the value zero also for the zero polynomial. -/
def degree (s : Finset ℕ) : ℕ := s.sup id

theorem le_degree {i : ℕ} {s : Finset ℕ} (hi : i ∈ s) : i ≤ degree s :=
  Finset.le_sup (f := id) hi

theorem degree_mem {s : Finset ℕ} (hs : s.Nonempty) : degree s ∈ s := by
  obtain ⟨i, hi, e⟩ := Finset.exists_mem_eq_sup s hs id
  simpa only [degree, e, id_eq] using hi

@[simp] theorem natDegree_toPolynomial (s : Finset ℕ) :
    (toPolynomial s).natDegree = degree s := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [degree]
  · apply Nat.le_antisymm
    · rw [← support_toPolynomial s] at hs
      have hne : toPolynomial s ≠ 0 := by
        intro e
        rw [e, support_zero] at hs
        exact Finset.not_nonempty_empty hs
      apply le_degree
      have hm : (toPolynomial s).natDegree ∈ (toPolynomial s).support :=
        mem_support_iff.mpr (leadingCoeff_ne_zero.mpr hne)
      simpa only [support_toPolynomial] using hm
    · apply le_natDegree_of_ne_zero
      simp [degree_mem hs]

theorem monic_toPolynomial {s : Finset ℕ} (hs : s.Nonempty) : (toPolynomial s).Monic := by
  rw [Monic, leadingCoeff, natDegree_toPolynomial, coeff_toPolynomial, ite_eq_left (degree_mem hs)]

/-- The sum of a range of encoded polynomials. -/
def sumRange (f : ℕ → Finset ℕ) : ℕ → Finset ℕ
  | 0 => ∅
  | n + 1 => add (sumRange f n) (f n)

@[simp] theorem toPolynomial_sumRange (f : ℕ → Finset ℕ) (n : ℕ) :
    toPolynomial (sumRange f n) = ∑ i ∈ Finset.range n, toPolynomial (f i) := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih => rw [sumRange, toPolynomial_add, Finset.sum_range_succ, ih]

/-- A degree measure which distinguishes the zero and unit polynomials. -/
private def size (s : Finset ℕ) : ℕ := if s.Nonempty then degree s + 1 else 0

private theorem size_eq_zero_of_not_nonempty {s : Finset ℕ} (hs : ¬s.Nonempty) :
    size s = 0 := by simp [size, hs]

private theorem size_eq_degree_succ {s : Finset ℕ} (hs : s.Nonempty) :
    size s = degree s + 1 := by simp [size, hs]

/-- Cancel the highest term in `a` by adding a shifted copy of `b`. -/
private def cancel (a b : Finset ℕ) : Finset ℕ := add a (shift (degree a - degree b) b)

private theorem lt_degree_of_mem_cancel {a b : Finset ℕ} (ha : a.Nonempty) (hb : b.Nonempty)
    (hab : degree b ≤ degree a) {i : ℕ} (hi : i ∈ cancel a b) : i < degree a := by
  have shift_le {j : ℕ} (hj : j ∈ shift (degree a - degree b) b) : j ≤ degree a := by
    obtain ⟨k, hk, e⟩ := Finset.mem_map.mp hj
    change degree a - degree b + k = j at e
    have := le_degree hk
    omega
  have htop : degree a ∈ shift (degree a - degree b) b :=
    Finset.mem_map.mpr ⟨degree b, degree_mem hb, Nat.sub_add_cancel hab⟩
  rw [cancel, add, Finset.mem_union, Finset.mem_sdiff, Finset.mem_sdiff] at hi
  rcases hi with ⟨hi, hnot⟩ | ⟨hi, hnot⟩
  · exact lt_of_le_of_ne (le_degree hi) fun e ↦ hnot (e ▸ htop)
  · exact lt_of_le_of_ne (shift_le hi) fun e ↦ hnot (e ▸ degree_mem ha)

private theorem size_cancel_lt {a b : Finset ℕ} (ha : a.Nonempty) (hb : b.Nonempty)
    (hab : degree b ≤ degree a) : size (cancel a b) < size a := by
  rw [size_eq_degree_succ ha]
  by_cases hc : (cancel a b).Nonempty
  · rw [size_eq_degree_succ hc]
    exact Nat.succ_lt_succ (lt_degree_of_mem_cancel ha hb hab (degree_mem hc))
  · rw [size_eq_zero_of_not_nonempty hc]
    exact Nat.zero_lt_succ _

/-- Remainder by top-term cancellation over `ZMod 2`, with remainder by zero set to the input. -/
def remainder (a b : Finset ℕ) : Finset ℕ :=
  if _h : a.Nonempty ∧ b.Nonempty ∧ degree b ≤ degree a then remainder (cancel a b) b else a
termination_by size a
decreasing_by exact size_cancel_lt _h.1 _h.2.1 _h.2.2

private theorem size_remainder_lt (a : Finset ℕ) {b : Finset ℕ} (hb : b.Nonempty) :
    size (remainder a b) < size b := by
  fun_induction remainder a b
  next _ ih => exact ih
  next a h =>
    by_cases ha : a.Nonempty
    · rw [size_eq_degree_succ ha, size_eq_degree_succ hb]
      exact Nat.succ_lt_succ (lt_of_not_ge fun hab ↦ h ⟨ha, hb, hab⟩)
    · rw [size_eq_zero_of_not_nonempty ha, size_eq_degree_succ hb]
      exact Nat.zero_lt_succ _

private theorem dvd_toPolynomial_cancel_iff {a b : Finset ℕ} {p : (ZMod 2)[X]}
    (hb : p ∣ toPolynomial b) : p ∣ toPolynomial (cancel a b) ↔ p ∣ toPolynomial a := by
  simp only [cancel, toPolynomial_add, toPolynomial_shift]
  have hm : p ∣ X ^ (degree a - degree b) * toPolynomial b := dvd_mul_of_dvd_right hb _
  constructor
  · intro h
    simpa only [add_sub_cancel_right] using dvd_sub h hm
  · exact fun h ↦ dvd_add h hm

private theorem dvd_toPolynomial_remainder_iff (a b : Finset ℕ) {p : (ZMod 2)[X]}
    (hb : p ∣ toPolynomial b) : p ∣ toPolynomial (remainder a b) ↔ p ∣ toPolynomial a := by
  fun_induction remainder a b
  next h ih => exact ih.trans (dvd_toPolynomial_cancel_iff hb)
  next _ => rfl

/-- The binary polynomial gcd. Every nonzero support already represents a monic polynomial. -/
def gcd (a b : Finset ℕ) : Finset ℕ :=
  if _h : b.Nonempty then gcd b (remainder a b) else a
termination_by size b
decreasing_by exact size_remainder_lt a _h

/-- The executable gcd has the common-divisor property. -/
theorem dvd_toPolynomial_gcd_iff (a b : Finset ℕ) (p : (ZMod 2)[X]) :
    p ∣ toPolynomial (gcd a b) ↔ p ∣ toPolynomial a ∧ p ∣ toPolynomial b := by
  fun_induction gcd a b
  next a b _ ih =>
    rw [ih]
    exact ⟨fun ⟨hb, hr⟩ ↦ ⟨(dvd_toPolynomial_remainder_iff a b hb).mp hr, hb⟩,
      fun ⟨ha, hb⟩ ↦ ⟨hb, (dvd_toPolynomial_remainder_iff a b hb).mpr ha⟩⟩
  next h => simp [Finset.not_nonempty_iff_eq_empty.mp h]

/-- The support of `(X + 1)^n`. -/
def binomial : ℕ → Finset ℕ
  | 0 => {0}
  | n + 1 => let s := binomial n; add (shift 1 s) s

@[simp] theorem toPolynomial_binomial (n : ℕ) :
    toPolynomial (binomial n) = (X + 1) ^ n := by
  induction n with
  | zero => simp [binomial, toPolynomial, ← C_mul_X_pow_eq_monomial]
  | succ n ih =>
    rw [binomial, toPolynomial_add, toPolynomial_shift, ih, pow_one, pow_succ', add_mul, one_mul]

/-- Clear the denominator of the substitution `(X+1)^4/X` in the binary encoding. -/
def clearedJ (s : Finset ℕ) : Finset ℕ :=
  sumRange (fun i ↦ if i ∈ s then shift (degree s - i) (binomial (4 * i)) else ∅)
    (degree s + 1)

@[simp] theorem toPolynomial_clearedJ (s : Finset ℕ) :
    toPolynomial (clearedJ s) = clearedJPolynomial (toPolynomial s) := by
  rw [clearedJ, toPolynomial_sumRange, clearedJPolynomial_eq_sum, natDegree_toPolynomial]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ s <;> simp [hi]

/-- The support of the normalized gcd of the cleared substitution and its reciprocal. -/
def edge (s : Finset ℕ) : Finset ℕ :=
  let v := clearedJ s
  gcd v (reflect (4 * degree s) v)

/-- For a nonzero input, `edge` computes the normalized edge polynomial. -/
theorem toPolynomial_edge {s : Finset ℕ} (hs : s.Nonempty) :
    toPolynomial (edge s) = edgePolynomial (toPolynomial s) := by
  let P := toPolynomial s
  let G := toPolynomial (edge s)
  have hp : P.Monic := monic_toPolynomial hs
  have hg (p : (ZMod 2)[X]) :
      p ∣ G ↔ p ∣ clearedJPolynomial P ∧ p ∣ reciprocalJPolynomial P := by
    simp only [G, edge, dvd_toPolynomial_gcd_iff, toPolynomial_reflect, toPolynomial_clearedJ,
      reciprocalJPolynomial_eq_reflect, P, natDegree_toPolynomial]
  obtain ⟨hGV, hGR⟩ := (hg G).mp dvd_rfl
  have hG₀ : G ≠ 0 := by
    intro h
    rw [h, zero_dvd_iff] at hGV
    exact (monic_clearedJPolynomial hp).ne_zero hGV
  have hgm : G.Monic := monic_toPolynomial <| by
    contrapose! hG₀
    simp [G, hG₀]
  have hback : edgePolynomial P ∣ G := (hg _).mpr
    ⟨edgePolynomial_dvd_clearedJPolynomial P, edgePolynomial_dvd_reciprocalJPolynomial P⟩
  exact (eq_of_monic_of_dvd_of_natDegree_le hgm (monic_edgePolynomial hp)
    (dvd_edgePolynomial hGV hGR) (natDegree_le_of_dvd hback hG₀)).symm

/-- Reduce ascending-degree integer coefficients modulo two, with zero default off the list. -/
def ofIntCoefficients (cs : List ℤ) : Finset ℕ :=
  (Finset.range cs.length).filter fun i ↦ (cs[i]?.getD 0 : ZMod 2) = 1

@[simp] theorem coeff_toPolynomial_ofIntCoefficients (cs : List ℤ) (i : ℕ) :
    (toPolynomial (ofIntCoefficients cs)).coeff i = (cs[i]?.getD 0 : ZMod 2) := by
  simp only [coeff_toPolynomial, ofIntCoefficients, Finset.mem_filter, Finset.mem_range]
  by_cases hi : i < cs.length
  · have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rcases h (cs[i]?.getD 0 : ZMod 2) with h | h
    · simp only [hi, h, true_and, zero_ne_one, ite_false]
    · simp only [hi, h, true_and, ite_true]
  · simp [hi, List.getElem?_eq_none (Nat.le_of_not_gt hi)]

/-- The executable list reduction is the coefficientwise polynomial ring homomorphism. -/
theorem toPolynomial_ofIntCoefficients {cs : List ℤ} {P : ℤ[X]}
    (h : ∀ i, cs[i]?.getD 0 = P.coeff i) :
    toPolynomial (ofIntCoefficients cs) = P.map (Int.castRingHom (ZMod 2)) := by
  ext i
  rw [coeff_toPolynomial_ofIntCoefficients, h, coeff_map]
  rfl

end NewmanParity.BinaryPolynomialSupport
