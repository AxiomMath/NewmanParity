module

public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Index bound for squarefree level

The cosets of `Γ₀(p)` for prime `p` inject into the projective line over `𝔽ₚ`
by reducing the first column. Taking intersections gives the factor needed
for the coefficient bound at squarefree level `6D`.
-/

public section

namespace NewmanParity

open CongruenceSubgroup
open scoped MatrixGroups BigOperators

private theorem projective_fin_two_eq_iff {K : Type*} [Field K]
    (v w : Fin 2 → K) (hv : v ≠ 0) (hw : w ≠ 0) :
    Projectivization.mk K v hv = Projectivization.mk K w hw ↔ v 0 * w 1 = v 1 * w 0 := by
  rw [Projectivization.mk_eq_mk_iff']
  constructor
  · rintro ⟨a, rfl⟩
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  · intro h
    by_cases h₀ : w 0 = 0
    · have h₁ : w 1 ≠ 0 := by
        intro h₁
        apply hw
        funext i
        fin_cases i <;> assumption
      refine ⟨v 1 / w 1, ?_⟩
      funext i
      fin_cases i
      · have hv₀ : v 0 = 0 := by simpa [h₀, h₁] using h
        simp [h₀, hv₀]
      · simp [div_mul_cancel₀ _ h₁]
    · refine ⟨v 0 / w 0, ?_⟩
      funext i
      fin_cases i
      · simp [div_mul_cancel₀ _ h₀]
      · change v 0 / w 0 * w 1 = v 1
        rw [div_mul_eq_mul_div, div_eq_iff h₀]
        exact h

private def firstColumn (p : ℕ) (A : SL(2, ℤ)) : Fin 2 → ZMod p := fun i ↦ (A i 0 : ZMod p)

private theorem firstColumn_ne_zero (p : ℕ) [Fact p.Prime] (A : SL(2, ℤ)) :
    firstColumn p A ≠ 0 := by
  intro h
  have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
    have hdet := A.property
    rw [Matrix.det_fin_two] at hdet
    exact hdet
  have hd : (A 0 0 : ZMod p) * A 1 1 - (A 0 1 : ZMod p) * A 1 0 = 1 := by
    simpa only [Int.cast_sub, Int.cast_mul, Int.cast_one] using
      congrArg (fun x : ℤ ↦ (x : ZMod p)) hdet
  have h0 : (A 0 0 : ZMod p) = 0 := congrFun h 0
  have h1 : (A 1 0 : ZMod p) = 0 := congrFun h 1
  simp [h0, h1] at hd

private theorem firstColumn_projective_eq_iff (p : ℕ) [Fact p.Prime] (A B : SL(2, ℤ)) :
    Projectivization.mk (ZMod p) (firstColumn p A) (firstColumn_ne_zero p A) =
        Projectivization.mk (ZMod p) (firstColumn p B) (firstColumn_ne_zero p B) ↔
      A⁻¹ * B ∈ Gamma0 p := by
  rw [projective_fin_two_eq_iff, Gamma0_mem]
  have hentry : (A⁻¹ * B : SL(2, ℤ)) 1 0 = A 0 0 * B 1 0 - A 1 0 * B 0 0 := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    simp [Matrix.SpecialLinearGroup.SL2_inv_expl A]
    ring
  rw [hentry]
  simp only [firstColumn, Int.cast_sub, Int.cast_mul, sub_eq_zero]

/-- The index of `Γ₀(p)` is at most the cardinality `p + 1` of the projective line. -/
theorem gamma0_index_le_of_prime (p : ℕ) (hp : p.Prime) : (Gamma0 p).index ≤ p + 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let f : SL(2, ℤ) ⧸ Gamma0 p → Projectivization (ZMod p) (Fin 2 → ZMod p) :=
    Quotient.lift (fun A ↦ Projectivization.mk (ZMod p) (firstColumn p A) (firstColumn_ne_zero p A))
      (fun A B h ↦ (firstColumn_projective_eq_iff p A B).mpr (QuotientGroup.leftRel_apply.mp h))
  have hf : Function.Injective f := by
    rintro ⟨A⟩ ⟨B⟩ h
    exact Quotient.sound <| QuotientGroup.leftRel_apply.mpr <|
      (firstColumn_projective_eq_iff p A B).mp h
  have h := Nat.card_le_card_of_injective f hf
  rw [Projectivization.card_of_finrank_two _ _ (by simp), Nat.card_zmod] at h
  exact h

/-- At squarefree level the index of `Γ₀(N)` is at most `∏ (p + 1)` over its prime factors. -/
theorem gamma0_index_le_primeFactors (N : ℕ) (hN : Squarefree N) :
    (Gamma0 N).index ≤ ∏ p ∈ N.primeFactors, (p + 1) := by
  classical
  have heq : Gamma0 N = ⨅ p : N.primeFactors, Gamma0 p.val := by
    apply Subgroup.ext
    intro A
    simp only [Subgroup.mem_iInf, Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · intro h ⟨p, hp⟩
      exact dvd_trans (by exact_mod_cast Nat.dvd_of_mem_primeFactors hp) h
    · intro h
      rw [Int.natCast_dvd]
      by_cases hA : (A 1 0).natAbs = 0
      · simp [hA]
      · have hs : N.primeFactors ⊆ (A 1 0).natAbs.primeFactors := fun p hp ↦
          Nat.mem_primeFactors.mpr
            ⟨Nat.prime_of_mem_primeFactors hp, Int.natCast_dvd.mp (h ⟨p, hp⟩), hA⟩
        simpa only [Nat.prod_primeFactors_of_squarefree hN] using
          (Nat.prod_primeFactors_dvd_iff hA).2 hs
  rw [heq]
  refine (Subgroup.index_iInf_le _).trans ?_
  calc
    _ ≤ ∏ p : N.primeFactors, (p.val + 1) :=
      Finset.prod_le_prod (fun p _ ↦
        gamma0_index_le_of_prime p.val (Nat.prime_of_mem_primeFactors p.property))
    _ = _ := Finset.prod_coe_sort N.primeFactors (· + 1)

/-- The index factor at level `6D` entering the squarefree coefficient bound. -/
theorem gamma0_index_six_mul_le (D : ℕ) (hD : D % 24 = 23) (hsq : Squarefree D) :
    (Gamma0 (6 * D)).index ≤ 12 * ∏ p ∈ D.primeFactors, (p + 1) := by
  have hcop : Nat.Coprime 6 D := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec]
    rw [show D % 6 = 5 by omega]
    decide
  have hsix : Squarefree (6 : ℕ) :=
    (Nat.squarefree_mul (show Nat.Coprime 2 3 by decide)).mpr
      ⟨Nat.prime_two.squarefree, Nat.prime_three.squarefree⟩
  refine (gamma0_index_le_primeFactors _ ((Nat.squarefree_mul hcop).mpr ⟨hsix, hsq⟩)).trans ?_
  rw [Nat.primeFactors_mul (by decide : (6 : ℕ) ≠ 0) hsq.ne_zero,
    Finset.prod_union hcop.disjoint_primeFactors]
  have h6 : (6 : ℕ).primeFactors = {2, 3} := by
    change (2 * 3 : ℕ).primeFactors = _
    rw [Nat.primeFactors_mul (by decide : (2 : ℕ) ≠ 0) (by decide : (3 : ℕ) ≠ 0),
      Nat.prime_two.primeFactors, Nat.prime_three.primeFactors]
    decide
  rw [h6]
  simp

end NewmanParity
