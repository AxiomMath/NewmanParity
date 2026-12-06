module

public import NewmanParity.CMArithmetic
public import Mathlib.GroupTheory.SpecificGroups.ZGroup
public import Mathlib.RingTheory.Norm.Basic
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm

/-!
# Cyclic sublattices of the CM ideal lattices

Multiplication by `√(-D) = 2ω - 1` scales each nonzero ideal lattice into itself
with index `D`. Squarefreeness of `D` makes the lattice quotient cyclic.
-/

public section

open scoped nonZeroDivisors

namespace NewmanParity

open NumberField QuadraticAlgebra

/-- The algebraic integer `√(-D) = 2ω - 1` in the maximal order. -/
noncomputable def cmSqrt (D : ℕ) (hD : D % 24 = 23) (hsq : Squarefree D) : 𝓞 (CMField D) :=
  cmOrderEquivRingOfIntegers D hD hsq ⟨-1, 2⟩

/-- The field norm of the square root of `-D` is `D`. -/
theorem cmSqrt_norm (D : ℕ) (hD : D % 24 = 23) (hsq : Squarefree D) :
    Algebra.norm ℤ (cmSqrt D hD hsq) = (D : ℤ) := by
  let e := (cmOrderEquivRingOfIntegers D hD hsq).toIntAlgEquiv
  change Algebra.norm ℤ (e ⟨-1, 2⟩) = _
  rw [Algebra.norm_eq_of_algEquiv e, Algebra.norm_eq_matrix_det
    (QuadraticAlgebra.basis (-(cmShift D : ℤ)) 1), Matrix.det_fin_two,
    Algebra.leftMulMatrix_apply]
  simp only [LinearMap.toMatrix_apply, QuadraticAlgebra.basis_apply_zero,
    QuadraticAlgebra.basis_apply_one]
  change ((⟨-1, 2⟩ : CMOrder D) * 1).re * ((⟨-1, 2⟩ : CMOrder D) * ω).im -
    ((⟨-1, 2⟩ : CMOrder D) * ω).re * ((⟨-1, 2⟩ : CMOrder D) * 1).im = _
  have h : 4 * (cmShift D : ℤ) = (D : ℤ) + 1 := by
    exact_mod_cast (show 4 * cmShift D = D + 1 by unfold cmShift; omega)
  simp
  linarith

private theorem isAddCyclic_of_squarefree_card (G : Type*) [AddCommGroup G]
    (hG : Squarefree (Nat.card G)) : IsAddCyclic G := by
  let : Finite (Multiplicative G) := Nat.finite_of_card_ne_zero hG.ne_zero
  let : IsZGroup (Multiplicative G) := IsZGroup.of_squarefree hG
  exact isCyclic_multiplicative_iff.mp inferInstance

/-- The quotient of an integral ideal by its `√(-D)` multiple has order `D`. -/
theorem cmSqrtIdeal_relIndex (D : ℕ) (hD : D % 24 = 23) (hsq : Squarefree D)
    (I : Ideal (𝓞 (CMField D))) (hI : I ≠ ⊥) :
    ((Ideal.span {cmSqrt D hD hsq} * I).toAddSubgroup).relIndex I.toAddSubgroup = D := by
  have hle : Ideal.span {cmSqrt D hD hsq} * I ≤ I := Ideal.mul_le_right
  have hr := AddSubgroup.relIndex_mul_index (show
    (Ideal.span {cmSqrt D hD hsq} * I).toAddSubgroup ≤ I.toAddSubgroup from hle)
  rw [← Ideal.absNorm_eq_index, ← Ideal.absNorm_eq_index, map_mul,
    Ideal.absNorm_span_singleton, cmSqrt_norm, Int.natAbs_natCast] at hr
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hI)) hr

/-- The same quotient is a cyclic additive group. -/
theorem cmSqrtIdeal_isAddCyclic (D : ℕ) (hD : D % 24 = 23) (hsq : Squarefree D)
    (I : Ideal (𝓞 (CMField D))) (hI : I ≠ ⊥) :
    IsAddCyclic (I.toAddSubgroup ⧸
      (Ideal.span {cmSqrt D hD hsq} * I).toAddSubgroup.addSubgroupOf I.toAddSubgroup) := by
  apply isAddCyclic_of_squarefree_card
  change Squarefree (((Ideal.span {cmSqrt D hD hsq} * I).toAddSubgroup).relIndex
    I.toAddSubgroup)
  rwa [cmSqrtIdeal_relIndex D hD hsq I hI]

end NewmanParity
