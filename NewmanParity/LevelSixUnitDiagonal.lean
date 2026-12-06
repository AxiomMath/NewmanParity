module

public import NewmanParity.LevelSixOrdinaryFibers
public import NewmanParity.LevelSixUnitDeterminants
import all NewmanParity.LevelSixDiagonalInvariance

/-!
# Ordinary diagonal product with trace prime to six

Keep the ordinary coordinate and its ordinary left cosets, rather than
folding the four cusps together. At determinant divisible by six the
trace-unit restriction will isolate the split elliptic discriminants.
-/

public section

open Matrix UpperHalfPlane
open scoped MatrixGroups BigOperators

namespace NewmanParity

private noncomputable def ordinaryCosetImage {n : ℕ} (hn : 0 < n)
    (C : LevelSixDeterminantCoset n) (z : ℍ) : ℂ :=
  Quotient.liftOn C (fun A : LevelSixDeterminantMatrix n ↦
    levelSixOrdinaryX (A.realMatrix hn • z)) (by
    rintro A B ⟨γ, hγ⟩
    change γ • B = A at hγ
    rw [← hγ, B.realMatrix_smul_smul hn γ z, levelSixOrdinaryX, levelSixOrdinaryX,
      levelSixOrdinaryEta_smul _ ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
        (CongruenceSubgroup.Gamma0_mem.mp γ.property))])

/-- The ordinary coordinate evaluated at any representative of a genuine
trace-unit left coset. -/
noncomputable def levelSixUnitDeterminantValue {n : ℕ} (hn : 0 < n)
    (C : LevelSixUnitDeterminantCoset n) (z : ℍ) : ℂ := ordinaryCosetImage hn C.val z

/-- Evaluation on the actual integral Möbius representative. -/
@[simp] theorem levelSixUnitDeterminantValue_mk {n : ℕ} (hn : 0 < n)
    (A : LevelSixDeterminantMatrix n) (hA : A.traceUnit) (z : ℍ) :
    levelSixUnitDeterminantValue hn
      ⟨Quotient.mk _ A, (levelSixDeterminantCosetTraceUnit_mk A).mpr hA⟩ z =
      levelSixOrdinaryX (A.realMatrix hn • z) := by
  unfold levelSixUnitDeterminantValue ordinaryCosetImage
  rfl

/-- Evaluation using a chosen representative of the actual left coset. -/
theorem levelSixUnitDeterminantValue_out {n : ℕ} (hn : 0 < n)
    (C : LevelSixUnitDeterminantCoset n) (z : ℍ) :
    levelSixUnitDeterminantValue hn C z =
      levelSixOrdinaryX ((Quotient.out C.val).realMatrix hn • z) := by
  unfold levelSixUnitDeterminantValue
  conv_lhs => rw [← Quotient.out_eq C.val]
  rfl

/-- The ordinary diagonal factor, with the genuine integral trace-unit
correspondence in the second argument. -/
@[expose] noncomputable def levelSixUnitDeterminantFactor {n : ℕ} (hn : 0 < n)
    (C : LevelSixUnitDeterminantCoset n) (z : ℍ) : ℂ :=
  levelSixOrdinaryX z - levelSixUnitDeterminantValue hn C z

/-- The ordinary product, each genuine trace-unit coset counted exactly once. -/
noncomputable def levelSixUnitDeterminantProduct {n : ℕ} (hn : 0 < n) (z : ℍ) : ℂ :=
  letI : Finite (LevelSixUnitDeterminantCoset n) := finite_levelSixUnitDeterminantCoset hn
  letI : Fintype (LevelSixUnitDeterminantCoset n) := Fintype.ofFinite _
  ∏ C : LevelSixUnitDeterminantCoset n, levelSixUnitDeterminantFactor hn C z

end NewmanParity
