module

public import NewmanParity.PartitionCount
public import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
import Mathlib.Order.Filter.AtTopBot.Finset

/-! The Euler product identity for the cardinality-defined partition numbers. -/

public section

namespace NewmanParity

open PowerSeries
open scoped PowerSeries.WithPiTopology

/-- The generating series of the unrestricted partition numbers. -/
noncomputable def partitionSeries (R : Type*) [CommRing R] : PowerSeries R :=
  PowerSeries.mk fun n => (partitionNumber n : R)

@[simp] theorem coeff_partitionSeries (R : Type*) [CommRing R] (n : ℕ) :
    (partitionSeries R).coeff n = (partitionNumber n : R) := coeff_mk _ _

private def partitionSeriesUpTo (R : Type*) [CommRing R] (k : ℕ) : PowerSeries R :=
  PowerSeries.mk fun n => (partitionCountUpTo k n : R)

private theorem one_sub_X_pow_mul_partitionSeriesUpTo (R : Type*) [CommRing R] (k : ℕ) :
    (1 - X ^ (k + 1)) * partitionSeriesUpTo R (k + 1) = partitionSeriesUpTo R k := by
  ext n
  rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul']
  by_cases h : k + 1 ≤ n
  · simp only [h, ite_true, partitionSeriesUpTo, coeff_mk]
    conv_lhs => lhs; rw [partitionCountUpTo_succ k n]
    simp [h]
  · simp only [h, ite_false, partitionSeriesUpTo, coeff_mk, sub_zero]
    conv_lhs => rw [partitionCountUpTo_succ k n]
    simp [h]

private theorem prod_mul_partitionSeriesUpTo (R : Type*) [CommRing R] (k : ℕ) :
    (∏ i ∈ Finset.range k, (1 - X ^ (i + 1))) * partitionSeriesUpTo R k = 1 := by
  induction k with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty, one_mul]
    ext n
    cases n <;> simp [partitionSeriesUpTo, partitionCountUpTo_zero]
  | succ k ih =>
    rw [Finset.prod_range_succ, mul_assoc, one_sub_X_pow_mul_partitionSeriesUpTo, ih]

/-- Multiplying the partition generating series by Euler's pentagonal series gives `1`. -/
theorem pentagonalSeries_mul_partitionSeries (R : Type*) [CommRing R] :
    pentagonalSeries R * partitionSeries R = 1 := by
  let : TopologicalSpace R := ⊥
  let : DiscreteTopology R := ⟨rfl⟩
  have hprod : Filter.Tendsto
      (fun k => ∏ i ∈ Finset.range k, (1 - X ^ (i + 1) : PowerSeries R))
      Filter.atTop (nhds (pentagonalSeries R)) :=
    (PowerSeries.WithPiTopology.hasProd_one_sub_X_pow R).comp Filter.tendsto_finset_range
  have hpart : Filter.Tendsto (partitionSeriesUpTo R) Filter.atTop (nhds (partitionSeries R)) := by
    rw [PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
    intro n
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [Filter.eventually_ge_atTop n] with k hk
    simp [partitionSeriesUpTo, partitionCountUpTo_eq_partitionNumber_of_le hk]
  have h := hprod.mul hpart
  simp only [prod_mul_partitionSeriesUpTo] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

end NewmanParity
