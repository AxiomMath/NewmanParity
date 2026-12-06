module

public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.GroupTheory.Index
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Tactic.FinCases

/-!
# The index at level 72

A coset is determined by its first column modulo 8 and modulo 9, up to unit
scaling. Each ring has twelve normalized primitive columns.
-/

public section

namespace NewmanParity

open CongruenceSubgroup
open scoped MatrixGroups

private def columnCode8 (a b : ZMod 8) : Fin 12 :=
  if a.val % 2 ≠ 0 then ⟨(b * a⁻¹).val, by have := (b * a⁻¹).val_lt; omega⟩
  else ⟨8 + (a * b⁻¹).val / 2, by have := (a * b⁻¹).val_lt; omega⟩

private def columnCode9 (a b : ZMod 9) : Fin 12 :=
  if a.val % 3 ≠ 0 then ⟨(b * a⁻¹).val, by have := (b * a⁻¹).val_lt; omega⟩
  else ⟨9 + (a * b⁻¹).val / 3, by have := (a * b⁻¹).val_lt; omega⟩

private theorem columnCode8_eq_iff (a b c d : ZMod 8)
    (hab : a.val % 2 ≠ 0 ∨ b.val % 2 ≠ 0) (hcd : c.val % 2 ≠ 0 ∨ d.val % 2 ≠ 0) :
    columnCode8 a b = columnCode8 c d ↔ a * d = b * c := by
  revert a b c d
  decide +kernel

private theorem columnCode9_eq_iff (a b c d : ZMod 9)
    (hab : a.val % 3 ≠ 0 ∨ b.val % 3 ≠ 0) (hcd : c.val % 3 ≠ 0 ∨ d.val % 3 ≠ 0) :
    columnCode9 a b = columnCode9 c d ↔ a * d = b * c := by
  revert a b c d
  decide +kernel

private theorem sl2_first_col_primitive (m p : ℕ) [NeZero m] (hpm : p ∣ m)
    (hp : p ≠ 1) (A : SL(2, ℤ)) :
    (A 0 0 : ZMod m).val % p ≠ 0 ∨ (A 1 0 : ZMod m).val % p ≠ 0 := by
  by_contra! h
  have hA : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using A.det_coe
  have hdiv (a : ℤ) (ha : (a : ZMod m).val % p = 0) : (p : ℤ) ∣ a := by
    have hm : (m : ℤ) ∣ a - ((a : ZMod m).val : ℤ) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      simp [Int.cast_sub]
    have hval := Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mod_eq_zero ha)
    have hn := (Int.natCast_dvd_natCast.mpr hpm).trans hm
    simpa using dvd_add hn hval
  have hunit : (p : ℤ) ∣ 1 := hA ▸ dvd_sub (dvd_mul_of_dvd_left (hdiv _ h.1) _)
    (dvd_mul_of_dvd_right (hdiv _ h.2) _)
  exact hp (by exact_mod_cast Int.eq_one_of_dvd_one (Int.natCast_nonneg _) hunit)

private def firstColumnCode (A : SL(2, ℤ)) : Fin 12 × Fin 12 :=
  (columnCode8 (A 0 0) (A 1 0), columnCode9 (A 0 0) (A 1 0))

private theorem firstColumnCode_eq_iff (A B : SL(2, ℤ)) :
    firstColumnCode A = firstColumnCode B ↔ A⁻¹ * B ∈ Gamma0 72 := by
  have h8 (C : SL(2, ℤ)) := sl2_first_col_primitive 8 2 (by decide) (by decide) C
  have h9 (C : SL(2, ℤ)) := sl2_first_col_primitive 9 3 (by decide) (by decide) C
  rw [firstColumnCode, firstColumnCode, Prod.mk.injEq,
    columnCode8_eq_iff _ _ _ _ (h8 A) (h8 B), columnCode9_eq_iff _ _ _ _ (h9 A) (h9 B),
    Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hentry : (A⁻¹ * B : SL(2, ℤ)) 1 0 = A 0 0 * B 1 0 - A 1 0 * B 0 0 := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    simp [Matrix.SpecialLinearGroup.SL2_inv_expl A]
    ring
  rw [hentry]
  have hdiv (n : ℕ) : ((A 0 0 : ZMod n) * (B 1 0 : ZMod n) =
        (A 1 0 : ZMod n) * (B 0 0 : ZMod n)) ↔
      (n : ℤ) ∣ A 0 0 * B 1 0 - A 1 0 * B 0 0 := by
    rw [← sub_eq_zero, ← Int.cast_mul, ← Int.cast_mul, ← Int.cast_sub,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
  rw [hdiv, hdiv]
  constructor
  · rintro ⟨ha, hb⟩
    have hcop : IsCoprime (8 : ℤ) 9 := ⟨-1, 1, by norm_num⟩
    exact hcop.mul_dvd ha hb
  · exact fun h ↦ ⟨dvd_trans (by decide) h, dvd_trans (by decide) h⟩

private def columnRep8 (i : Fin 12) : ℕ × ℕ :=
  if i.val < 8 then (1, i.val) else (2 * (i.val - 8), 1)

private def columnRep9 (i : Fin 12) : ℕ × ℕ :=
  if i.val < 9 then (1, i.val) else (3 * (i.val - 9), 1)

private def combineColumn (a b : ℕ) : ℕ := (9 * a + 64 * b) % 72

private def integralColumn (i j : Fin 12) : ℤ × ℤ :=
  let u := combineColumn (columnRep8 i).1 (columnRep9 j).1
  let v := combineColumn (columnRep8 i).2 (columnRep9 j).2
  let b := if v = 0 then 72 else v
  let a := if u.Coprime b then u else if (u + 72).Coprime b then u + 72 else u + 144
  (a, b)

private theorem integralColumn_spec : ∀ i j : Fin 12,
    let p := integralColumn i j
    p.1.gcd p.2 = 1 ∧ columnCode8 p.1 p.2 = i ∧ columnCode9 p.1 p.2 = j := by
  decide +kernel

private def matrixRep (i j : Fin 12) : SL(2, ℤ) :=
  let p := integralColumn i j
  ⟨!![p.1, -p.1.gcdB p.2; p.2, p.1.gcdA p.2], by
    rw [Matrix.det_fin_two_of]
    have hg := Int.gcd_eq_gcd_ab p.1 p.2
    rw [(integralColumn_spec i j).1] at hg
    push_cast at hg
    linarith⟩

/-- The exact number of cosets of `Γ₀(72)` in the full modular group. -/
theorem gamma0_index_seventyTwo : (Gamma0 72).index = 144 := by
  let F : SL(2, ℤ) ⧸ Gamma0 72 → Fin 12 × Fin 12 := Quotient.lift firstColumnCode
    fun A B h ↦ (firstColumnCode_eq_iff A B).mpr (QuotientGroup.leftRel_apply.mp h)
  have hinj : Function.Injective F := by
    rintro ⟨A⟩ ⟨B⟩ h
    exact Quotient.sound (QuotientGroup.leftRel_apply.mpr ((firstColumnCode_eq_iff A B).mp h))
  have hsurj : Function.Surjective F := by
    rintro ⟨i, j⟩
    refine ⟨QuotientGroup.mk (matrixRep i j), ?_⟩
    change (columnCode8 _ _, columnCode9 _ _) = (i, j)
    exact Prod.ext (integralColumn_spec i j).2.1 (integralColumn_spec i j).2.2
  rw [Subgroup.index_eq_card, Nat.card_congr (Equiv.ofBijective F ⟨hinj, hsurj⟩)]
  simp [Nat.card_eq_fintype_card]

end NewmanParity
