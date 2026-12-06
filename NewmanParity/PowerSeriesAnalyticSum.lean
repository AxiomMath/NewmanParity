module

public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.Ring

/-!
# Evaluation of convergent formal power series

These identities separate formal series operations from actual convergence.
The Cauchy product uses absolute convergence of complex series.
-/

public section

namespace NewmanParity

open PowerSeries

/-- Actual convergence of a complex formal power series at a point. -/
@[expose] def PowerSeriesHasSum (P : PowerSeries ℂ) (q a : ℂ) : Prop :=
  HasSum (fun n : ℕ ↦ P.coeff n * q ^ n) a

namespace PowerSeriesHasSum

protected theorem add {P Q : PowerSeries ℂ} {q x y : ℂ}
    (h₁ : PowerSeriesHasSum P q x) (h₂ : PowerSeriesHasSum Q q y) :
    PowerSeriesHasSum (P + Q) q (x + y) := by
  refine ((show HasSum _ _ from h₁).add (show HasSum _ _ from h₂)).congr_fun fun n ↦ ?_
  simp only [map_add, add_mul]

protected theorem sub {P Q : PowerSeries ℂ} {q x y : ℂ}
    (h₁ : PowerSeriesHasSum P q x) (h₂ : PowerSeriesHasSum Q q y) :
    PowerSeriesHasSum (P - Q) q (x - y) := by
  refine ((show HasSum _ _ from h₁).sub (show HasSum _ _ from h₂)).congr_fun fun n ↦ ?_
  simp only [map_sub, sub_mul]

protected theorem mul {P Q : PowerSeries ℂ} {q a b : ℂ}
    (hP : PowerSeriesHasSum P q a) (hQ : PowerSeriesHasSum Q q b) :
    PowerSeriesHasSum (P * Q) q (a * b) := by
  let f (n : ℕ) := P.coeff n * q ^ n
  let g (n : ℕ) := Q.coeff n * q ^ n
  have hf : HasSum f a := hP
  have hg : HasSum g b := hQ
  have hprod := summable_mul_of_summable_norm
    (summable_norm_iff.mpr hf.summable) (summable_norm_iff.mpr hg.summable)
  have h := (summable_sum_mul_antidiagonal_of_summable_mul hprod).hasSum
  rw [← hf.summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal hg.summable hprod,
    hf.tsum_eq, hg.tsum_eq] at h
  refine h.congr_fun fun n ↦ ?_
  rw [coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have he : i.1 + i.2 = n := Finset.mem_antidiagonal.mp hi
  dsimp only [f, g]
  rw [← he, pow_add]
  ring

protected theorem pow {P : PowerSeries ℂ} {q a : ℂ} (h : PowerSeriesHasSum P q a)
    (k : ℕ) : PowerSeriesHasSum (P ^ k) q (a ^ k) := by
  induction k with
  | zero =>
    simp only [pow_zero]
    unfold PowerSeriesHasSum
    refine (hasSum_ite_eq 0 (1 : ℂ) _).congr_fun fun n ↦ ?_
    by_cases hn : n = 0 <;> simp [hn]
  | succ k ih => simpa only [pow_succ] using ih.mul h

protected theorem expand {P : PowerSeries ℂ} {q a : ℂ} {k : ℕ} (hk : k ≠ 0)
    (h : PowerSeriesHasSum P (q ^ k) a) : PowerSeriesHasSum (P.expand k hk) q a := by
  let f (n : ℕ) := (P.expand k hk).coeff n * q ^ n
  have inj : Function.Injective (fun n : ℕ ↦ k * n) :=
    fun _ _ h ↦ Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hk) h
  have hz (j : ℕ) (hj : j ∉ Set.range (fun n : ℕ ↦ k * n)) : f j = 0 := by
    dsimp only [f]
    rw [coeff_expand_of_not_dvd _ _ _ (fun ⟨n, hn⟩ ↦ hj ⟨n, hn.symm⟩), zero_mul]
  change HasSum f a
  apply (inj.hasSum_iff hz).mp
  have h' : HasSum (fun n : ℕ ↦ P.coeff n * (q^k)^n) a := h
  refine h'.congr_fun fun n ↦ ?_
  dsimp only [f, Function.comp_apply]
  rw [coeff_expand_mul, pow_mul]

protected theorem X_pow_mul {P : PowerSeries ℂ} {q a : ℂ} (m : ℕ)
    (h : PowerSeriesHasSum P q a) : PowerSeriesHasSum (X ^ m * P) q (q ^ m * a) := by
  let f (n : ℕ) := (X ^ m * P).coeff n * q ^ n
  have hz : ∑ i ∈ Finset.range m, f i = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    dsimp only [f]
    rw [coeff_X_pow_mul', ite_eq_right (Nat.not_le_of_lt (Finset.mem_range.mp hi)), zero_mul]
  change HasSum f (q^m * a)
  rw [← add_zero (q^m * a), ← hz]
  apply (hasSum_nat_add_iff m).mp
  have h' : HasSum (fun n : ℕ ↦ q^m * (P.coeff n * q^n)) (q^m * a) :=
    (show HasSum (fun n : ℕ ↦ P.coeff n * q^n) a from h).mul_left _
  refine h'.congr_fun fun n ↦ ?_
  simp only [f, coeff_X_pow_mul, pow_add]
  ring

protected theorem rescale {P : PowerSeries ℂ} {q a u : ℂ} (h : PowerSeriesHasSum P (u * q) a) :
    PowerSeriesHasSum (PowerSeries.rescale u P) q a := by
  refine (show HasSum _ _ from h).congr_fun fun n ↦ ?_
  rw [coeff_rescale, mul_pow]
  ring

protected theorem C_mul {P : PowerSeries ℂ} {q a : ℂ} (u : ℂ) (h : PowerSeriesHasSum P q a) :
    PowerSeriesHasSum (C u * P) q (u * a) := by
  refine (show HasSum _ _ from h).mul_left u |>.congr_fun fun n ↦ ?_
  rw [coeff_C_mul, mul_assoc]

protected theorem sum {ι : Type*} (s : Finset ι) {P : ι → PowerSeries ℂ} {q : ℂ} {a : ι → ℂ}
    (h : ∀ i ∈ s, PowerSeriesHasSum (P i) q (a i)) :
    PowerSeriesHasSum (∑ i ∈ s, P i) q (∑ i ∈ s, a i) := by
  refine (hasSum_sum (f := fun i n ↦ (P i).coeff n * q^n) h).congr_fun fun n ↦ ?_
  rw [map_sum, Finset.sum_mul]

end PowerSeriesHasSum

end NewmanParity
