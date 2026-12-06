module

public import NewmanParity.JacobiUnitTraceArithmetic
public import NewmanParity.JacobiSplitResidues
public import NewmanParity.LevelSixFaberTraceHecke
public import NewmanParity.Partitions
import NewmanParity.PowerSeriesAnalyticSum
import Mathlib.Tactic.LinearCombination

/-!
# Recovering the first split CM trace row

The actual unit coefficients depend only on the discriminant. The finite
signed-index sums of such coefficients form a triangular system, with two
leading terms from the frequencies `1` and `-1`.
-/

public section

open UpperHalfPlane Complex PowerSeries Function
open scoped BigOperators Real

namespace NewmanParity

/-- All elliptic unit residues give the same actual normalized theta component. -/
theorem zagierJacobiSixThetaComponent_eq_one_of_unit (τ : ℍ) {r : ℤ}
    (hr : IsUnit (r : ZMod 6)) :
    zagierJacobiSixThetaComponent τ r = zagierJacobiSixThetaComponent τ 1 := by
  let j := (r + 6) % 12 - 6
  let k := (r + 6) / 12
  have hj₁ : -6 ≤ j := by dsimp [j]; omega
  have hj₂ : j ≤ 5 := by dsimp [j]; omega
  have he : r = j + 12 * k := by dsimp [j,k]; omega
  have hu : IsUnit (j : ZMod 6) := by
    have hcast : (r : ZMod 6) = j := by
      rw [he]; push_cast
      rw [show (12 : ZMod 6) = 0 by decide, zero_mul, add_zero]
    rwa [hcast] at hr
  have hj : j = -5 ∨ j = -1 ∨ j = 1 ∨ j = 5 := by
    interval_cases j <;> first | decide | exact False.elim ((by decide : ¬ IsUnit (_ : ZMod 6)) hu)
  rw [he, zagierJacobiSixThetaComponent_shift]
  rcases hj with (hj | hj | hj | hj)
  · rw [hj, zagierJacobiSixThetaComponent_neg, zagierJacobiSixThetaComponent_one_eq_five]
  · rw [hj, zagierJacobiSixThetaComponent_neg]
  · rw [hj]
  · rw [hj, zagierJacobiSixThetaComponent_one_eq_five]

private theorem ellipticCoeff_eq_component_product (τ : ℍ) (r : ℤ) :
    zagierJacobiSixEllipticCoeff τ r =
      exp (2 * π * I * (r : ℂ)^2 * τ / 24) * zagierJacobiSixThetaComponent τ r := by
  rw [zagierJacobiSixThetaComponent, ← mul_assoc, ← exp_add]
  ring_nf
  simp

private theorem qExpansion_zagierJacobiSixEllipticCoeff_unit (r : ℤ) (k : ℕ)
    (hr : IsUnit (r : ZMod 6)) (hk : r ^ 2 = 24 * (k : ℤ) + 1) :
    qExpansion 1 (fun z ↦ zagierJacobiSixEllipticCoeff z r) =
      X ^ k * qExpansion 1 (fun z ↦ zagierJacobiSixEllipticCoeff z 1) := by
  let f (j : ℤ) := fun z : ℍ ↦ zagierJacobiSixEllipticCoeff z j
  ext m
  symm
  refine UpperHalfPlane.qExpansion_coeff_unique (f := f r)
    (c := fun n ↦ (X ^ k * qExpansion 1 (f 1)).coeff n) one_pos
    (UpperHalfPlane.analyticAt_cuspFunction_zero one_pos
      (periodic_zagierJacobiSixEllipticCoeff _) (mdifferentiable_zagierJacobiSixEllipticCoeff _)
      (bdd_zagierJacobiSixEllipticCoeff _)) ?_ m
  intro z
  have hz : PowerSeriesHasSum (qExpansion 1 (f 1)) (Periodic.qParam 1 (z : ℂ)) (f 1 z) := by
    simpa only [PowerSeriesHasSum, smul_eq_mul] using UpperHalfPlane.hasSum_qExpansion
      one_pos (periodic_zagierJacobiSixEllipticCoeff 1)
      (mdifferentiable_zagierJacobiSixEllipticCoeff 1) (bdd_zagierJacobiSixEllipticCoeff 1) z
  have he := hz.X_pow_mul k
  have hf : f r z = Periodic.qParam 1 (z : ℂ) ^ k * f 1 z := by
    dsimp only [f]
    rw [ellipticCoeff_eq_component_product, ellipticCoeff_eq_component_product z 1,
      zagierJacobiSixThetaComponent_eq_one_of_unit z hr, ← mul_assoc, Periodic.qParam,
      ← exp_natCast_mul, ← exp_add]
    congr 2
    have hkc : (r : ℂ)^2 = 24 * (k : ℂ) + 1 := by exact_mod_cast hk
    rw [hkc]
    push_cast
    ring
  simpa only [hf, PowerSeriesHasSum, smul_eq_mul] using he

/-- Row index attached to a split opposite discriminant. -/
@[expose] def levelSixFirstTraceRow (d : ℕ) : ℕ := (d + 1) / 24

theorem mul_levelSixFirstTraceRow {d : ℕ} (hd : d ≡ 23 [MOD 24]) :
    24 * levelSixFirstTraceRow d = d + 1 := by
  simpa [levelSixFirstTraceRow, progressionIndex_def] using
    mul_progressionIndex hd (m := 1) (by decide)

theorem LevelSixUnitTraceIndex.firstTraceRow_spec {m : ℕ} (Q : LevelSixUnitTraceIndex (6*m)) :
    0 < levelSixFirstTraceRow Q.discriminant ∧ levelSixFirstTraceRow Q.discriminant ≤ m := by
  have hd := Q.split (dvd_mul_right 6 m)
  have hq := Q.discriminant_eq
  push_cast at hq
  have hmul := mul_levelSixFirstTraceRow hd
  have hpos := Q.discriminant_pos
  have hu : 1 ≤ Q.val ^ 2 := by
    have hne : Q.val ≠ 0 := by
      intro h
      have he := Q.property.2
      rw [h, Int.cast_zero] at he
      exact (by decide : ¬ IsUnit (0 : ZMod 6)) he
    exact Int.add_one_le_of_lt (sq_pos_of_ne_zero hne)
  exact ⟨by omega, by omega⟩

/-- The actual Jacobi coefficient at a unit signed trace equals the coefficient
at frequency one for the same discriminant. -/
theorem zagierJacobiSixActualCoeff_eq_firstTraceRow {m : ℕ} (Q : LevelSixUnitTraceIndex (6*m)) :
    zagierJacobiSixActualCoeff m Q.val =
      zagierJacobiSixActualCoeff (levelSixFirstTraceRow Q.discriminant) 1 := by
  let n := levelSixFirstTraceRow Q.discriminant
  let k := m - n
  have hn : n ≤ m := Q.firstTraceRow_spec.2
  have hD := mul_levelSixFirstTraceRow (Q.split (dvd_mul_right 6 m))
  have hd := Q.discriminant_eq
  push_cast at hd
  have hk : Q.val ^ 2 = 24 * (k : ℤ) + 1 := by
    rw [show (k : ℤ) = (m : ℤ) - (n : ℤ) by exact Nat.cast_sub hn]
    change 24 * n = Q.discriminant + 1 at hD
    omega
  rw [← qExpansion_zagierJacobiSixEllipticCoeff,
    qExpansion_zagierJacobiSixEllipticCoeff_unit _ _ Q.property.2 hk,
    PowerSeries.coeff_X_pow_mul', ite_eq_left (show k ≤ m by omega),
    qExpansion_zagierJacobiSixEllipticCoeff]
  congr 1
  omega

private theorem firstTraceRow_eq_iff {m : ℕ} (Q : LevelSixUnitTraceIndex (6*m)) :
    levelSixFirstTraceRow Q.discriminant = m ↔ Q.val = 1 ∨ Q.val = -1 := by
  have hm := mul_levelSixFirstTraceRow (Q.split (dvd_mul_right 6 m))
  have hq := Q.discriminant_eq
  push_cast at hq
  constructor
  · intro h
    rw [h] at hm
    have he : Q.val ^ 2 = (1 : ℤ)^2 := by
      calc
        Q.val ^ 2 = 1 := by omega
        _ = _ := by decide
    exact sq_eq_sq_iff_eq_or_eq_neg.mp he
  · intro h
    have he : Q.val ^ 2 = 1 := by rcases h with (h | h) <;> rw [h] <;> decide
    rw [he] at hq
    omega

/-- The signed trace index transform is injective on positive coefficient rows.
Only two diagonal terms survive, corresponding to the two signs of one. -/
theorem eq_zero_of_levelSixFirstTraceRow_sum_eq_zero (f : ℕ → ℂ)
    (hf : ∀ m > 0,
      letI : Finite (LevelSixUnitTraceIndex (6*m)) := finite_levelSixUnitTraceIndex _
      letI : Fintype (LevelSixUnitTraceIndex (6*m)) := Fintype.ofFinite _
      (∑ Q : LevelSixUnitTraceIndex (6*m), f (levelSixFirstTraceRow Q.discriminant)) = 0) :
    ∀ m > 0, f m = 0 := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
      intro hm
      let : Finite (LevelSixUnitTraceIndex (6*m)) := finite_levelSixUnitTraceIndex _
      let : Fintype (LevelSixUnitTraceIndex (6*m)) := Fintype.ofFinite _
      let a : LevelSixUnitTraceIndex (6*m) := ⟨1, by constructor <;> norm_num; omega⟩
      let b : LevelSixUnitTraceIndex (6*m) := ⟨-1, by constructor <;> norm_num; omega⟩
      have hab : a ≠ b := by intro h; have h' := congrArg Subtype.val h; norm_num [a,b] at h'
      let S : Finset (LevelSixUnitTraceIndex (6*m)) := {a,b}
      have hS (Q : LevelSixUnitTraceIndex (6*m)) : Q ∈ S ↔
          levelSixFirstTraceRow Q.discriminant = m := by
        rw [firstTraceRow_eq_iff]
        simp only [S, Finset.mem_insert, Finset.mem_singleton]
        exact or_congr (show Q.val = a.val ↔ Q = a from ⟨Subtype.ext, congrArg Subtype.val⟩).symm
          (show Q.val = b.val ↔ Q = b from ⟨Subtype.ext, congrArg Subtype.val⟩).symm
      have h := hf m hm
      rw [← Finset.sum_subset (s₁ := S) (Finset.subset_univ S) (fun Q _ hQ ↦
        ih (levelSixFirstTraceRow Q.discriminant)
          (lt_of_le_of_ne Q.firstTraceRow_spec.2 (mt (hS Q).mpr hQ)) Q.firstTraceRow_spec.1)] at h
      have ha : levelSixFirstTraceRow a.discriminant = m := (firstTraceRow_eq_iff _).mpr (.inl rfl)
      have hb : levelSixFirstTraceRow b.discriminant = m := (firstTraceRow_eq_iff _).mpr (.inr rfl)
      simp only [S, Finset.sum_pair hab, ha, hb] at h
      linear_combination h / 2

/-- The index-one Faber polynomial is the variable, since the Hauptmodul
has vanishing constant term. -/
theorem levelSixFaber_one : levelSixFaber ℂ 1 = Polynomial.X := by
  rw [levelSixFaber, show (1 : ℕ) = 0 + 1 from rfl,
    faberPolynomial_succ _ (constantCoeff_levelSixRegular ℂ),
    faberPolynomial_zero _ (constantCoeff_levelSixRegular ℂ)]
  simp
  rw [← coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_derivative]
  simp

end NewmanParity
