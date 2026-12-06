module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-! Partition numbers and the admissible quadratic progression. -/

public section

namespace NewmanParity

/-- The number of multisets of positive integers with sum `n`. -/
noncomputable def partitionNumber (n : ℕ) : ℕ := Fintype.card (Nat.Partition n)

theorem partitionNumber_def (n : ℕ) : partitionNumber n = Fintype.card (Nat.Partition n) := by
  unfold partitionNumber
  exact Eq.refl _

@[simp] theorem partitionNumber_zero : partitionNumber 0 = 1 := Fintype.card_unique

@[simp] theorem partitionNumber_one : partitionNumber 1 = 1 := Fintype.card_unique

/-- An admissible multiplier is positive and relatively prime to six. -/
def Admissible (m : ℕ) : Prop := 0 < m ∧ m.Coprime 6

theorem admissible_iff {m : ℕ} : Admissible m ↔ 0 < m ∧ m.Coprime 6 := Iff.rfl

instance (m : ℕ) : Decidable (Admissible m) :=
  inferInstanceAs (Decidable (0 < m ∧ m.Coprime 6))

theorem Admissible.pos {m : ℕ} (hm : Admissible m) : 0 < m := hm.1

theorem Admissible.coprime {m : ℕ} (hm : Admissible m) : m.Coprime 6 := hm.2

/-- The discriminants considered in the quadratic progression, with sign reversed. -/
def EligibleDiscriminant (D : ℕ) : Prop := 0 < D ∧ Squarefree D ∧ D ≡ 23 [MOD 24]

/-- The index of the partition value at multiplier `m` and discriminant `-D`. -/
def progressionIndex (D m : ℕ) : ℕ := (D * m ^ 2 + 1) / 24

theorem progressionIndex_def (D m : ℕ) : progressionIndex D m = (D * m ^ 2 + 1) / 24 := by
  unfold progressionIndex
  exact Eq.refl _

theorem admissible_sq_modEq {m : ℕ} (hm : Admissible m) : m ^ 2 ≡ 1 [MOD 24] := by
  have hgcd : (m % 24).gcd 6 = 1 := by
    have heq : m % 24 % 6 = m % 6 := Nat.mod_mod_of_dvd m (by decide : 6 ∣ 24)
    have hc : m.gcd 6 = 1 := hm.2
    calc
      (m % 24).gcd 6 = (6 : ℕ).gcd (m % 24) := Nat.gcd_comm ..
      _ = (m % 24 % 6).gcd 6 := Nat.gcd_rec ..
      _ = (m % 6).gcd 6 := congrArg (fun n : ℕ => n.gcd 6) heq
      _ = (6 : ℕ).gcd m := (Nat.gcd_rec ..).symm
      _ = m.gcd 6 := Nat.gcd_comm ..
      _ = 1 := hc
  have hres : m ≡ m % 24 [MOD 24] := by simp [Nat.ModEq]
  refine (hres.pow 2).trans ?_
  generalize h : m % 24 = a at hgcd ⊢
  have ha : a < 24 := h ▸ Nat.mod_lt m (by decide)
  interval_cases a <;> first | exact (by decide) | contradiction

theorem dvd_progressionNumerator {D m : ℕ} (hD : D ≡ 23 [MOD 24]) (hm : Admissible m) :
    24 ∣ D * m ^ 2 + 1 := by
  have h := (hD.mul (admissible_sq_modEq hm)).add (Nat.ModEq.refl 1)
  exact Nat.dvd_of_mod_eq_zero (h.trans (by decide : 23 * 1 + 1 ≡ 0 [MOD 24]))

theorem mul_progressionIndex {D m : ℕ} (hD : D ≡ 23 [MOD 24]) (hm : Admissible m) :
    24 * progressionIndex D m = D * m ^ 2 + 1 :=
  Nat.mul_div_cancel' (dvd_progressionNumerator hD hm)

theorem discriminant_le_index_bound {D m : ℕ} (hD : D ≡ 23 [MOD 24]) (hm : Admissible m) :
    D ≤ 24 * progressionIndex D m - 1 := by
  rw [mul_progressionIndex hD hm, Nat.add_sub_cancel]
  exact Nat.le_mul_of_pos_right _ (pow_pos hm.1 2)

/-- Multipliers at which the partition number has the prescribed residue modulo two. -/
def ParityMultipliers (D residue : ℕ) : Set ℕ :=
  {m | Admissible m ∧ partitionNumber (progressionIndex D m) % 2 = residue}

@[simp] theorem mem_parityMultipliers {D residue m : ℕ} :
    m ∈ ParityMultipliers D residue ↔
      Admissible m ∧ partitionNumber (progressionIndex D m) % 2 = residue := Iff.rfl

theorem exists_least_parityMultiplier {D residue : ℕ} (h : (ParityMultipliers D residue).Nonempty) :
    ∃ m, IsLeast (ParityMultipliers D residue) m := by
  classical
  exact ⟨Nat.find h, Nat.find_spec h, fun _ hmem => Nat.find_min' h hmem⟩

/-- Equality of indices forces equality of the square-free parts. -/
theorem discriminant_eq_of_progressionIndex_eq {D E m n : ℕ}
    (hD : EligibleDiscriminant D) (hE : EligibleDiscriminant E)
    (hm : Admissible m) (hn : Admissible n)
    (heq : progressionIndex D m = progressionIndex E n) : D = E := by
  have hprod : D * m ^ 2 = E * n ^ 2 := by
    have h₁ := mul_progressionIndex hD.2.2 hm
    have h₂ := mul_progressionIndex hE.2.2 hn
    omega
  apply Nat.eq_of_factorization_eq hD.1.ne' hE.1.ne'
  intro p
  have hg := congrArg (fun k : ℕ => k.factorization p) hprod
  simp only [Nat.factorization_mul hD.1.ne' (pow_ne_zero _ hm.1.ne'),
    Nat.factorization_mul hE.1.ne' (pow_ne_zero _ hn.1.ne'), Nat.factorization_pow,
    Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul] at hg
  have hbD := hD.2.1.natFactorization_le_one p
  have hbE := hE.2.1.natFactorization_le_one p
  omega

/-- A cubic gap in the discriminants forces an increase in the indices. -/
theorem progressionIndex_lt_of_cube_lt {D E m n : ℕ} (hD : 0 < D)
    (hcD : D ≡ 23 [MOD 24]) (hcE : E ≡ 23 [MOD 24])
    (hm : Admissible m) (hn : Admissible n) (hsmall : m < D) (hgap : D ^ 3 < E) :
    progressionIndex D m < progressionIndex E n := by
  have hpow : m ^ 2 < D ^ 2 := pow_lt_pow_left₀ hsmall (Nat.zero_le m) (by decide)
  have hh : D * m ^ 2 < D ^ 3 := by
    rw [show D ^ 3 = D * D ^ 2 by ring]
    exact Nat.mul_lt_mul_of_pos_left hpow hD
  have hbound := discriminant_le_index_bound hcE hn
  have heq := mul_progressionIndex hcD hm
  omega

end NewmanParity
