module

public import NewmanParity.LevelSixDeterminantCuspData
public import NewmanParity.LevelSixDiagonalInvariance
import all NewmanParity.LevelSixDiagonalInvariance
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Ring.Int.Units

/-!
# Ordinary level-six matrices whose trace is a unit modulo six

Multiplication by a level-six element scales the trace modulo six by
its diagonal unit. At determinant divisible by six, the elliptic matrices
retained by this test have split discriminant, including imprimitive forms.
-/

public section

open Matrix
open scoped MatrixGroups

namespace NewmanParity

/-- The trace-unit test on genuine integral determinant matrices. -/
@[expose] def LevelSixDeterminantMatrix.traceUnit {n : ℕ}
    (A : LevelSixDeterminantMatrix n) : Prop :=
  IsUnit (((A.matrix 0 0 + A.matrix 1 1 : ℤ) : ZMod 6))

private theorem zmod6_eq_of_mul_eq_one (a d : ZMod 6) (h : a * d = 1) : a = d := by
  decide +revert

private theorem gamma_diagonal_zmod6 (γ : CongruenceSubgroup.Gamma0 6) :
    (γ.val 0 0 : ZMod 6) = (γ.val 1 1 : ZMod 6) ∧ IsUnit (γ.val 0 0 : ZMod 6) := by
  have hc := CongruenceSubgroup.Gamma0_mem.mp γ.property
  have h := congrArg (fun x : ℤ ↦ (x : ZMod 6)) γ.val.det_coe
  rw [Matrix.det_fin_two] at h
  push_cast at h
  rw [hc, mul_zero, sub_zero] at h
  exact ⟨zmod6_eq_of_mul_eq_one _ _ h, IsUnit.of_mul_eq_one _ h⟩

/-- The test is unchanged under every ordinary left equivalence, not just
under choice of a cusp representative. -/
theorem LevelSixDeterminantMatrix.traceUnit_smul_iff {n : ℕ}
    (γ : CongruenceSubgroup.Gamma0 6) (A : LevelSixDeterminantMatrix n) :
    (γ • A).traceUnit ↔ A.traceUnit := by
  have hγ := gamma_diagonal_zmod6 γ
  have hγc := CongruenceSubgroup.Gamma0_mem.mp γ.property
  have hAc := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr A.level
  rw [LevelSixDeterminantMatrix.traceUnit, LevelSixDeterminantMatrix.traceUnit, A.smul_matrix,
    Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  push_cast
  simp only [hγc, hAc, mul_zero, zero_mul, add_zero, zero_add, ← hγ.1, ← mul_add]
  refine ⟨?_, hγ.2.mul⟩
  intro hu
  obtain ⟨u, he⟩ := hγ.2
  simpa only [← mul_assoc, ← he, Units.inv_mul, one_mul] using
    u⁻¹.isUnit.mul hu

/-- Descend the trace-unit test to actual ordinary left cosets. -/
def levelSixDeterminantCosetTraceUnit {n : ℕ} (C : LevelSixDeterminantCoset n) : Prop :=
  Quotient.lift (fun A : LevelSixDeterminantMatrix n ↦ A.traceUnit)
    (by
      intro A B h
      obtain ⟨γ, hγ⟩ := h
      exact propext (hγ ▸ B.traceUnit_smul_iff γ)) C

/-- The genuine ordinary subcorrespondence cut out by a trace prime to six. -/
abbrev LevelSixUnitDeterminantCoset (n : ℕ) :=
  { C : LevelSixDeterminantCoset n // levelSixDeterminantCosetTraceUnit C }

@[simp] theorem levelSixDeterminantCosetTraceUnit_mk {n : ℕ} (A : LevelSixDeterminantMatrix n) :
    levelSixDeterminantCosetTraceUnit (Quotient.mk _ A) ↔ A.traceUnit := Iff.rfl

/-- The trace-unit subcorrespondence is finite. -/
theorem finite_levelSixUnitDeterminantCoset {n : ℕ} (hn : 0 < n) :
    Finite (LevelSixUnitDeterminantCoset n) := by
  let : Finite (LevelSixDeterminantCoset n) := finite_levelSixDeterminantCoset hn
  infer_instance

private theorem traceUnit_gammaRightMultiply_iff {n : ℕ}
    (γ : CongruenceSubgroup.Gamma0 6) (M : LevelSixDeterminantMatrix n) :
    (gammaRightMultiply γ M).traceUnit ↔ M.traceUnit := by
  change IsUnit (((((M.matrix * γ.val.val) 0 0 + (M.matrix * γ.val.val) 1 1) : ℤ) : ZMod 6))
    ↔ M.traceUnit
  have he : ((((M.matrix * γ.val.val) 0 0 + (M.matrix * γ.val.val) 1 1 : ℤ) : ZMod 6)) =
      (((((γ • M).matrix 0 0 + (γ • M).matrix 1 1) : ℤ) : ZMod 6)) := by
    simpa only [M.smul_matrix, Matrix.trace, Fin.sum_univ_two, Matrix.diag] using
      congrArg (fun t : ℤ ↦ (t : ZMod 6)) (Matrix.trace_mul_comm M.matrix γ.val.val)
  rw [he]
  exact M.traceUnit_smul_iff γ

/-- The ordinary action on a trace-unit coset is defined by actual right multiplication. -/
noncomputable def levelSixUnitDeterminantGammaRightEquiv {n : ℕ}
    (γ : CongruenceSubgroup.Gamma0 6) :
    LevelSixUnitDeterminantCoset n ≃ LevelSixUnitDeterminantCoset n :=
  (gammaCosetRightEquiv γ).subtypeEquiv (fun C ↦
    Quotient.inductionOn C fun M ↦ (traceUnit_gammaRightMultiply_iff γ M).symm)

/-- Integral Atkin–Lehner transport preserves the full integer trace. -/
theorem LevelSixDeterminantMatrix.trace_atkinConj {n : ℕ}
    (p : Bool) (M : LevelSixDeterminantMatrix n) : (M.atkinConj p).matrix.trace = M.matrix.trace := by
  let W := (genMatrix p).matrix
  have h := congrArg (fun B ↦ Matrix.trace (B * W.adjugate)) (atkinConj_spec p M)
  change (W * (M.atkinConj p).matrix * W.adjugate).trace = (M.matrix * W * W.adjugate).trace at h
  rw [Matrix.trace_mul_comm (W * (M.atkinConj p).matrix), Matrix.mul_assoc,
    ← Matrix.mul_assoc W.adjugate, Matrix.adjugate_mul,
    Matrix.mul_adjugate, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
    Matrix.mul_one, Matrix.trace_smul, Matrix.trace_smul] at h
  have hdet : W.det ≠ 0 := by
    rw [show W.det = (genDegree p : ℤ) from (genMatrix p).determinant]
    exact_mod_cast (genDegree_pos p).ne'
  exact mul_left_cancel₀ hdet h

private theorem traceUnit_atkinConj_iff {n : ℕ} (p : Bool) (M : LevelSixDeterminantMatrix n) :
    (M.atkinConj p).traceUnit ↔ M.traceUnit := by
  simpa only [LevelSixDeterminantMatrix.traceUnit, Matrix.trace, Fin.sum_univ_two,
    Matrix.diag] using
    congrArg (fun r : ℤ ↦ IsUnit (r : ZMod 6)) (M.trace_atkinConj p) |>.to_iff

/-- Both Atkin–Lehner conjugations permute the genuine trace-unit correspondence. -/
noncomputable def levelSixUnitDeterminantAtkinEquiv {n : ℕ} (p : Bool) :
    LevelSixUnitDeterminantCoset n ≃ LevelSixUnitDeterminantCoset n :=
  (atkinCosetEquiv p).subtypeEquiv (fun C ↦
    Quotient.inductionOn C fun M ↦ (traceUnit_atkinConj_iff p M).symm)

private theorem zmod24_sq_of_unit6_small (r : ℤ) (hr : 0 ≤ r) (hr' : r < 24)
    (hu : IsUnit (r : ZMod 6)) : (r : ZMod 24) ^ 2 = 1 := by
  have h : ∀ t : Fin 24, IsUnit ((t.val : ℤ) : ZMod 6) →
      ((t.val : ℤ) : ZMod 24) ^ 2 = 1 := by decide
  have htoNat : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr
  have ht : r.toNat < 24 := by omega
  exact htoNat ▸ h ⟨r.toNat, ht⟩ (htoNat.symm ▸ hu)

/-- The trace-unit constraint selects the single split discriminant class. -/
theorem zmod24_sq_of_unit6 (r : ℤ) (hu : IsUnit (r : ZMod 6)) : (r : ZMod 24) ^ 2 = 1 := by
  let s := r % 24
  have h24 : (24 : ℤ) ∣ r - s := by
    refine ⟨r / 24, ?_⟩
    dsimp only [s]
    omega
  have h6 : (6 : ℤ) ∣ r - s := (show (6 : ℤ) ∣ 24 by decide).trans h24
  have hr6 := ((ZMod.intCast_eq_intCast_iff_dvd_sub s r 6).mpr h6).symm
  have hr24 := ((ZMod.intCast_eq_intCast_iff_dvd_sub s r 24).mpr h24).symm
  rw [hr6] at hu
  rw [hr24]
  exact zmod24_sq_of_unit6_small s (Int.emod_nonneg r (by decide))
    (Int.emod_lt_of_pos r (by decide)) hu

/-- With `6 ∣ n`, the signed discriminant `4n−r²` of any allowed elliptic
matrix is congruent to `−1` modulo 24. No primitivity is used. -/
theorem sub_trace_sq_eq_neg_one_zmod24 {n : ℕ} (hn : 6 ∣ n) (r : ℤ)
    (hr : IsUnit (r : ZMod 6)) : (((4 * (n : ℤ) - r ^ 2 : ℤ) : ZMod 24)) = -1 := by
  obtain ⟨m, rfl⟩ := hn
  push_cast
  rw [zmod24_sq_of_unit6 r hr]
  ring_nf
  rw [show (24 : ZMod 24) = 0 by decide, mul_zero, add_zero]

end NewmanParity
