module

public import NewmanParity.LZJacobiBinarySeries
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# The nine split coefficients at infinity

The level-576 split comparison needs the coefficients of the eta-compensated
series with ordinary indices `0 ≤ n ≤ 8`, corresponding to discriminants
`d = 24*n−1` through `191`. In the sparse binary core only four triangular
degrees occur below nine. The finite calculation counts products of their
monomials.
-/

public section

open PowerSeries
open scoped ArithmeticFunction.sigma

namespace NewmanParity

private noncomputable def jet9 (R : Type*) [CommRing R] : PowerSeries R →+*
    PowerSeries R ⧸ Ideal.span {(X : PowerSeries R)^9} :=
  Ideal.Quotient.mk _

private theorem jet9_eq_iff {R : Type*} [CommRing R] (f g : PowerSeries R) :
    jet9 R f = jet9 R g ↔ ∀ n < 9, f.coeff n = g.coeff n := by
  rw [jet9, Ideal.Quotient.eq, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
  simp only [map_sub, sub_eq_zero]

private theorem jet9_X_pow {R : Type*} [CommRing R] {m : ℕ} (hm : 9 ≤ m) :
    jet9 R (X^m) = 0 := by
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [pow_add]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))

private abbrev F₂ := ZMod 2
private abbrev L₂ := AddMonoidAlgebra F₂ ℤ
private abbrev Mono := ℕ × ℤ

local instance : CharP (AddMonoidAlgebra (ZMod 2) ℤ) 2 :=
  charP_of_injective_ringHom (f := algebraMap F₂ L₂) (by
    intro a b h
    have hc := congrArg (fun P : L₂ ↦ P.coeff 0) h
    change (AddMonoidAlgebra.single (0 : ℤ) a).coeff 0 =
      (AddMonoidAlgebra.single (0 : ℤ) b).coeff 0 at hc
    simpa using hc) 2

local instance : CharP (PowerSeries (AddMonoidAlgebra (ZMod 2) ℤ)) 2 :=
  charP_of_injective_ringHom (f := C)
    (by intro a b h; simpa only [constantCoeff_C] using congrArg constantCoeff h) 2

private noncomputable def monomial (a : Mono) : PowerSeries L₂ :=
  X^a.1 * C (AddMonoidAlgebra.single a.2 1)

private noncomputable def row (l : List Mono) : PowerSeries L₂ := (l.map monomial).sum

private theorem mono_add (a b : Mono) : monomial (a + b) = monomial a * monomial b := by
  simp only [monomial, Prod.fst_add, Prod.snd_add, pow_add]
  have hz : (AddMonoidAlgebra.single a.2 1 : L₂) * AddMonoidAlgebra.single b.2 1 =
      AddMonoidAlgebra.single (a.2 + b.2) 1 := by
    rw [AddMonoidAlgebra.single_mul_single, one_mul]
  rw [← hz, map_mul]
  ac_rfl

private def cross (a b : List Mono) : List Mono :=
  (a.flatMap (fun i ↦ b.map (fun j ↦ i + j))).filter (fun i ↦ i.1 < 9)

private def frobenius (k : ℕ) (a : List Mono) : List Mono :=
  (a.map (fun i ↦ (2^k) • i)).filter (fun i ↦ i.1 < 9)

private theorem row_append (a b : List Mono) : row (a ++ b) = row a + row b := by
  simp [row]

private theorem row_shift (a : Mono) (b : List Mono) :
    row (b.map (fun j ↦ a + j)) = monomial a * row b := by
  induction b with
  | nil => simp [row]
  | cons b l ih => change monomial (a+b) + row (List.map (fun j ↦ a+j) l) = _
                   rw [mono_add, ih]
                   simp [row, mul_add]

private theorem row_flatMap (a b : List Mono) :
    row (a.flatMap (fun i ↦ b.map (fun j ↦ i + j))) = row a * row b := by
  induction a with
  | nil => simp [row]
  | cons a l ih =>
    rw [List.flatMap_cons, row_append, row_shift, ih]
    simp [row, add_mul]

private theorem row_scale (k : ℕ) (a : List Mono) :
    row (a.map (fun i ↦ (2^k) • i)) = (row a)^(2^k) := by
  have hmono (n : ℕ) (i : Mono) : monomial (n • i) = (monomial i)^n := by
    induction n with
    | zero => simp [monomial]
    | succ n ih => rw [succ_nsmul, mono_add, ih, pow_succ]
  induction a with
  | nil => simp [row, zero_pow (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0))]
  | cons a l ih =>
    change monomial ((2^k) • a) + row (List.map (fun i ↦ (2^k) • i) l) = _
    rw [hmono, ih]
    change _ = (monomial a + row l)^(2^k)
    rw [add_pow_expChar_pow (monomial a) (row l) 2 k]

private theorem jet9_row_filter (a : List Mono) :
    jet9 L₂ (row (a.filter (fun i ↦ i.1 < 9))) = jet9 L₂ (row a) := by
  induction a with
  | nil => rfl
  | cons a l ih =>
    by_cases h : a.1 < 9
    · rw [List.filter_cons, show (decide (a.1 < 9)) = true from decide_eq_true h]
      simp only [ite_true, row, List.map_cons, List.sum_cons, map_add] at ih ⊢
      rw [ih]
    · have hz : jet9 L₂ (monomial a) = 0 := by
        simp [monomial, jet9_X_pow (by omega : 9 ≤ a.1)]
      rw [List.filter_cons, show (decide (a.1 < 9)) = false from decide_eq_false h]
      simp only [Bool.false_eq_true, ite_false, row, List.map_cons, List.sum_cons, map_add] at ih ⊢
      rw [ih, hz, zero_add]

private theorem jet9_cross (a b : List Mono) :
    jet9 L₂ (row (cross a b)) = jet9 L₂ (row a) * jet9 L₂ (row b) := by
  rw [cross, jet9_row_filter, row_flatMap, map_mul]

private theorem jet9_frobenius (k : ℕ) (a : List Mono) :
    jet9 L₂ (row (frobenius k a)) = (jet9 L₂ (row a))^(2^k) := by
  rw [frobenius, jet9_row_filter, row_scale, map_pow]

private theorem row_coeff (a : List Mono) (n : ℕ) (r : ℤ) :
    ((row a).coeff n).coeff r = (a.count (n,r) : F₂) := by
  induction a with
  | nil => simp [row]
  | cons a l ih =>
    change ((monomial a + row l).coeff n).coeff r = _
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih]
    obtain ⟨k, s⟩ := a
    simp only [monomial, coeff_mul_C, coeff_X_pow, List.count_cons]
    by_cases hn : n = k <;> by_cases hr : r = s <;>
      simp only [hn, hr, eq_comm (a := k) (b := n), eq_comm (a := s) (b := r),
        beq_iff_eq, Prod.mk.injEq, and_self, and_true, and_false, ite_true,
        ite_false, zero_mul, one_mul, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_zero,
        Finsupp.single_apply, Finsupp.zero_apply, Nat.cast_add, Nat.cast_one, zero_add, add_comm]

private def oddHalf : List Mono := [(0,-1), (1,1), (3,-3), (6,3)]
private def evenHalf : List Mono := [(0,0), (1,-2), (3,2), (6,-4)]
private def bothHalf : List Mono := oddHalf ++ evenHalf

private noncomputable def zMono (r : ℤ) : L₂ := AddMonoidAlgebra.single r 1

set_option maxHeartbeats 700000 in
-- Expand the two finite coefficient sums separately at each of the nine degrees.
private theorem jet9_half :
    jet9 L₂ (jacobiHalfQSeries (zMono 1) (zMono (-1))) = jet9 L₂ (row bothHalf) := by
  apply (jet9_eq_iff _ _).mpr
  intro n hn
  interval_cases n <;>
    simp only [jacobiHalfQSeries, jacobiSparseSeries, coeff_mk, Finset.sum_range_succ,
      Finset.sum_range_zero, row, bothHalf, oddHalf, evenHalf, List.cons_append, List.nil_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, monomial, coeff_mul_C, coeff_X_pow,
      map_add, zMono] <;>
    norm_num [jacobiTriangular, add_assoc, add_comm, add_left_comm]

set_option maxHeartbeats 700000 in
-- Expand the two finite coefficient sums separately at each of the nine degrees.
private theorem jet9_halfOdd :
    jet9 L₂ (jacobiHalfOddQSeries (zMono 1) (zMono (-1))) = jet9 L₂ (row oddHalf) := by
  apply (jet9_eq_iff _ _).mpr
  intro n hn
  interval_cases n <;>
    simp only [jacobiHalfOddQSeries, jacobiSparseSeries, coeff_mk, Finset.sum_range_succ,
      Finset.sum_range_zero, row, oddHalf, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, monomial, coeff_mul_C, coeff_X_pow, map_add, zMono] <;>
    norm_num [jacobiTriangular, Nat.even_iff, add_assoc, add_comm, add_left_comm]

private def tailDegrees : List Mono := [(1,0),(2,0),(4,0),(8,0)]

private theorem small_sigma_parity (n : ℕ) (hn : n < 9) :
    (((if n = 0 then 0 else (σ 3 n : ℤ)) : ℤ) : F₂) = ↑(tailDegrees.count (n,0)) ∧
    (((if n = 0 then 0 else (5 * (σ 3 n : ℤ) + 7 * (σ 5 n : ℤ)) / 4) : ℤ) : F₂) =
      ↑(tailDegrees.count (n,0)) := by
  interval_cases n <;> simp only [ArithmeticFunction.sigma_apply] <;> decide +kernel

private theorem row_scalar (a : List Mono) (ha : ∀ i ∈ a, i.2 = 0) (n : ℕ) :
    (row a).coeff n = AddMonoidAlgebra.single 0 (↑(a.count (n,0)) : F₂) := by
  ext r
  rw [row_coeff]
  by_cases h : r = 0
  · subst r; rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
  · rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne h]
    rw [List.count_eq_zero.mpr (fun hr ↦ h (ha (n,r) hr)), Nat.cast_zero]

private theorem row_tail_scalar (n : ℕ) :
    (row tailDegrees).coeff n = AddMonoidAlgebra.single 0 (↑(tailDegrees.count (n,0)) : F₂) :=
  row_scalar tailDegrees (by simp [tailDegrees, or_imp, forall_and]) n

private theorem jet9_sigma :
    jet9 L₂ (PowerSeries.map (Int.castRingHom L₂) (jacobiEisensteinTailInt 3)) =
      jet9 L₂ (row tailDegrees) := by
  apply (jet9_eq_iff _ _).mpr
  intro n hn
  rw [coeff_map, jacobiEisensteinTailInt, coeff_mk, row_tail_scalar]
  change (↑(if n = 0 then 0 else (σ 3 n : ℤ)) : L₂) = _
  rw [← map_intCast (algebraMap F₂ L₂), (small_sigma_parity n hn).1]
  rfl

private theorem jet9_mixed :
    jet9 L₂ (PowerSeries.map (Int.castRingHom L₂) jacobiMixedTailInt) =
      jet9 L₂ (row tailDegrees) := by
  apply (jet9_eq_iff _ _).mpr
  intro n hn
  rw [coeff_map, jacobiMixedTailInt, coeff_mk, row_tail_scalar]
  change (↑(if n = 0 then 0 else (5 * (σ 3 n : ℤ) + 7 * (σ 5 n : ℤ))/4) : L₂) = _
  rw [← map_intCast (algebraMap F₂ L₂), (small_sigma_parity n hn).2]
  rfl

private theorem jet9_tail_combination :
    (jet9 L₂ (row tailDegrees))^2 + jet9 L₂ (row tailDegrees) = jet9 L₂ (row [(1,0)]) := by
  have hs := jet9_frobenius 1 tailDegrees
  change _ = (jet9 L₂ (row tailDegrees))^2 at hs
  rw [← hs, ← map_add, ← row_append]
  apply (jet9_eq_iff _ _).mpr
  intro n hn
  ext r
  rw [row_coeff, row_coeff]
  by_cases hr : r = 0
  · subst r; interval_cases n <;> decide +kernel
  · change ([(2,0),(4,0),(8,0),(1,0),(2,0),(4,0),(8,0)].count (n,r) : F₂) = _
    simp only [List.count_cons, List.count_nil, beq_iff_eq, Prod.mk.injEq, Ne.symm hr,
      and_false, ite_false, zero_add]

private def halfProduct : List Mono := cross oddHalf evenHalf

private def coreRow : List Mono :=
  cross [(0,6)]
    (cross (frobenius 1 bothHalf) (cross (frobenius 2 halfProduct) halfProduct) ++
     cross (cross (frobenius 3 bothHalf) (frobenius 1 bothHalf)) (cross halfProduct [(1,0)]))

private theorem jet9_halfSum : jet9 L₂ (row bothHalf) + jet9 L₂ (row oddHalf) =
    jet9 L₂ (row evenHalf) := by
  have h₂ : (2 : PowerSeries L₂) = 0 := CharP.cast_eq_zero _ 2
  rw [← map_add, bothHalf, row_append, add_right_comm, ← two_mul, h₂, zero_mul, zero_add]

private theorem jet9_core :
    jet9 L₂ (jacobiBinaryCoreQ (zMono 1) (zMono (-1))) = jet9 L₂ (row coreRow) := by
  unfold jacobiBinaryCoreQ
  simp only [map_add, map_mul, map_pow, jet9_half, jet9_halfOdd, jet9_halfSum, jet9_sigma,
    jet9_mixed, jet9_tail_combination, coreRow, halfProduct, jet9_cross, jet9_frobenius, row_append]
  have hz : (C (zMono 1) : PowerSeries L₂)^6 = row [(0,6)] := by
    rw [← map_pow]
    simp only [zMono, row, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, monomial, pow_zero, one_mul, pow_succ, AddMonoidAlgebra.single_mul_single,
      AddMonoidAlgebra.one_def]
    rfl
  rw [← map_pow, hz]
  norm_num only [Nat.reducePow]
  rw [show (5 : ℕ) = 4 + 1 by decide, pow_add, pow_one,
    show (10 : ℕ) = 8 + 2 by decide, pow_add, mul_assoc]

private def etaRow : List Mono := [(0,0),(1,0),(2,0),(5,0),(7,0)]

private theorem small_pentagonal_index (i : ℤ) (h : pentagonal i < 9) : -2 ≤ i ∧ i ≤ 2 := by
  constructor
  · by_contra! hi
    have hf : pentagonal (-3) ≤ pentagonal i :=
      pentagonal_strictAntiOn.antitoneOn (by simp; omega) (by simp) (by omega)
    exact (by norm_num [pentagonal_def] : ¬ pentagonal (-3) < 9) (hf.trans_lt h)
  · by_contra! hi
    have hf : pentagonal 3 ≤ pentagonal i :=
      pentagonal_strictMonoOn.monotoneOn (by simp) (by simp; omega) (by omega)
    exact (by norm_num [pentagonal_def] : ¬ pentagonal 3 < 9) (hf.trans_lt h)

private theorem etaCoeff_small (n : ℕ) (hn : n < 9) :
    (etaProduct F₂).coeff n = (etaRow.count (n,0) : F₂) := by
  by_cases h : n ∈ Set.range pentagonal
  · obtain ⟨i, rfl⟩ := h
    obtain ⟨hi₁, hi₂⟩ := small_pentagonal_index i hn
    rw [etaProduct, coeff_pentagonalSeries_pentagonal, Int.coe_negOnePow,
      show (-1 : F₂) = 1 by decide, one_pow]
    interval_cases i <;> norm_num [pentagonal_def] <;> decide +kernel
  · rw [etaProduct, coeff_pentagonalSeries_eq_zero _ h]
    interval_cases n
    · exact (h ⟨0, by norm_num [pentagonal_def]⟩).elim
    · exact (h ⟨1, by norm_num [pentagonal_def]⟩).elim
    · exact (h ⟨(-1), by norm_num [pentagonal_def]⟩).elim
    · decide +kernel
    · decide +kernel
    · exact (h ⟨2, by norm_num [pentagonal_def]⟩).elim
    · decide +kernel
    · exact (h ⟨(-2), by norm_num [pentagonal_def]⟩).elim
    · decide +kernel

private theorem jet9_eta :
    jet9 L₂ (PowerSeries.map (algebraMap F₂ L₂) (etaProduct F₂)) = jet9 L₂ (row etaRow) := by
  apply (jet9_eq_iff _ _).mpr
  intro n hn
  rw [coeff_map, etaCoeff_small _ hn, row_scalar etaRow (by simp [etaRow, or_imp, forall_and])]
  rfl

private def etaPowRow : List Mono := cross etaRow (frobenius 1 etaRow)

private theorem jet9_eta_pow :
    jet9 L₂ (PowerSeries.map (algebraMap F₂ L₂) (etaProduct F₂ ^ 35)) =
      jet9 L₂ (row etaPowRow) := by
  have hp := jet9_frobenius 5 etaRow
  change jet9 L₂ (row (frobenius 5 etaRow)) = (jet9 L₂ (row etaRow))^32 at hp
  have hrow : frobenius 5 etaRow = [(0,0)] := by decide +kernel
  have hunit : row [(0,0)] = 1 := by
    simp only [row, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      monomial, pow_zero, one_mul, ← AddMonoidAlgebra.one_def, map_one]
  rw [hrow, hunit, map_one] at hp
  have hsq := jet9_frobenius 1 etaRow
  change _ = (jet9 L₂ (row etaRow))^2 at hsq
  rw [map_pow, map_pow, jet9_eta, etaPowRow, jet9_cross, hsq,
    show (35 : ℕ) = 3 + 32 by decide, pow_add, ← hp, mul_one,
    show (3 : ℕ) = 1 + 2 by decide, pow_add, pow_one]

set_option maxRecDepth 4096 in
-- Kernel reduction counts the two finite lists of Laurent monomials.
private theorem jet9_splitCore : jet9 F₂ splitJacobiBinaryCore = jet9 F₂ (etaProduct F₂ ^ 35) := by
  apply (jet9_eq_iff _ _).mpr
  intro n hn
  have hc := (jet9_eq_iff _ _).mp jet9_core n hn
  have he := congrArg (fun P : L₂ ↦ P.coeff 0) ((jet9_eq_iff _ _).mp jet9_eta_pow n hn)
  rw [coeff_map] at he
  have hmap (a : F₂) : (algebraMap F₂ L₂) a = AddMonoidAlgebra.single 0 a := rfl
  rw [hmap, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same, row_coeff] at he
  rw [splitJacobiBinaryCore, binaryLaurentMoment, coeff_mk]
  change ((jacobiBinaryCoreQ (zMono 1) (zMono (-1))).coeff n).coeff 1 = _
  rw [hc, row_coeff, he]
  interval_cases n <;> decide +kernel

/-- The split Jacobi series, multiplied by the Euler factor of eta, is
congruent to `1` through ordinary degree eight. The calculation is exact for
actual Jacobi coefficients, after the harmless odd denominator `3^6` is cleared. -/
theorem coeff_splitJacobiOddClearedSeries (n : ℕ) (hn : n < 9) :
    (PowerSeries.map (Int.castRingHom (ZMod 2)) splitJacobiOddClearedSeries).coeff n =
      if n = 0 then 1 else 0 := by
  suffices h : jet9 F₂ (PowerSeries.map (Int.castRingHom F₂) splitJacobiOddClearedSeries) =
      jet9 F₂ 1 by
    simpa only [coeff_one] using (jet9_eq_iff _ _).mp h n hn
  have hE : IsUnit (etaProduct F₂ ^ 35) :=
    (isUnit_iff_constantCoeff.mpr (by simp : IsUnit (etaProduct F₂).constantCoeff)).pow _
  apply (hE.map (jet9 F₂)).mul_left_cancel
  rw [← map_mul, eta_pow_mul_splitJacobiOddClearedSeries, jet9_splitCore, map_one, mul_one]

end NewmanParity
