module

public import NewmanParity.LevelSixHeckeForms
import all NewmanParity.LevelSixHeckeForms
import Mathlib.RingTheory.Int.Basic

/-!
# Prime determinant cosets at level six

For a prime `p` away from six the ordinary left cosets have their usual
upper-triangular representatives, indexed by the projective line over `𝔽ₚ`.
-/

public section

open Matrix
open scoped MatrixGroups

namespace NewmanParity

/-- At determinant `n` coprime to six, left equivalence is exactly the
integrality of the matrix obtained by multiplying by the adjugate and dividing by `n`. -/
theorem LevelSixDeterminantMatrix.leftOrbitRel_iff_dvd {n : ℕ} (hn : 0 < n)
    (hc : n.Coprime 6) (A B : LevelSixDeterminantMatrix n) :
    (∃ g : CongruenceSubgroup.Gamma0 6, g • B = A) ↔
      ∀ i j, (n : ℤ) ∣ (A.matrix * B.matrix.adjugate) i j := by
  constructor
  · rintro ⟨g, rfl⟩ i j
    rw [B.smul_matrix, Matrix.mul_assoc, Matrix.mul_adjugate, B.determinant,
      Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply, smul_eq_mul]
    exact dvd_mul_right _ _
  · intro h
    have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
    choose g hg using h
    let G : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of g
    have hG : A.matrix * B.matrix.adjugate = (n : ℤ) • G := by
      ext i j
      exact hg i j
    have hGB : G * B.matrix = A.matrix := by
      have hh := congrArg (· * B.matrix) hG
      rw [Matrix.mul_assoc, Matrix.adjugate_mul, B.determinant, Matrix.mul_smul, Matrix.mul_one,
        Matrix.smul_mul] at hh
      ext i j
      exact mul_left_cancel₀ hn' (congrFun (congrFun hh.symm i) j)
    have hdet : G.det = 1 := by
      have hh := congrArg Matrix.det hGB
      rw [Matrix.det_mul, A.determinant, B.determinant] at hh
      exact mul_right_cancel₀ hn' (hh.trans (one_mul _).symm)
    have hcop : IsCoprime (6 : ℤ) (n : ℤ) := by
      apply Int.isCoprime_iff_nat_coprime.mpr
      simpa using hc.symm
    have hlev : (6 : ℤ) ∣ G 1 0 := by
      apply hcop.dvd_of_dvd_mul_left
      rw [show (n : ℤ) * G 1 0 = (A.matrix * B.matrix.adjugate) 1 0 from
        (congrFun (congrFun hG 1) 0).symm]
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val']
      exact dvd_add (A.level.mul_right _) (dvd_mul_of_dvd_right (dvd_neg.mpr B.level) _)
    let U : SL(2, ℤ) := ⟨G, hdet⟩
    have hU : U ∈ CongruenceSubgroup.Gamma0 6 :=
      CongruenceSubgroup.Gamma0_mem.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hlev)
    exact ⟨⟨U, hU⟩, LevelSixDeterminantMatrix.ext hGB⟩

/-- The integral upper-triangular representative; `none` denotes the point at infinity. -/
@[expose] def levelSixHeckePrimeRepresentative (p : ℕ) : Option (ZMod p) →
    LevelSixDeterminantMatrix p
  | none => ⟨!![(p : ℤ), 0; 0, 1], by simp [Matrix.det_fin_two_of], dvd_zero _⟩
  | some t => ⟨!![1, (t.val : ℤ); 0, (p : ℤ)], by simp [Matrix.det_fin_two_of], dvd_zero _⟩

private theorem zmod_prime_cast_self (p : ℕ) : ((p : ℤ) : ZMod p) = 0 := by
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr dvd_rfl

private theorem primeRep_dvd_eq {p : ℕ} (hp : p.Prime) (i j : Option (ZMod p))
    (h : ∀ k l, (p : ℤ) ∣ ((levelSixHeckePrimeRepresentative p i).matrix *
      (levelSixHeckePrimeRepresentative p j).matrix.adjugate) k l) : i = j := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some t =>
      have h' := h 1 1
      change (p : ℤ) ∣ (!![(p : ℤ), 0; 0, 1] *
        (!![1, (t.val : ℤ); 0, (p : ℤ)]).adjugate) 1 1 at h'
      rw [Matrix.adjugate_fin_two_of] at h'
      have hp1 : p ∣ 1 := by exact_mod_cast (by simpa [Matrix.mul_apply, Fin.sum_univ_two] using h' :
        (p : ℤ) ∣ (1 : ℤ))
      exact False.elim (hp.not_dvd_one hp1)
  | some s =>
    cases j with
    | none =>
      have h' := h 0 0
      change (p : ℤ) ∣ (!![1, (s.val : ℤ); 0, (p : ℤ)] *
        (!![(p : ℤ), 0; 0, 1]).adjugate) 0 0 at h'
      rw [Matrix.adjugate_fin_two_of] at h'
      have hp1 : p ∣ 1 := by exact_mod_cast (by simpa [Matrix.mul_apply, Fin.sum_univ_two] using h' :
        (p : ℤ) ∣ (1 : ℤ))
      exact False.elim (hp.not_dvd_one hp1)
    | some t =>
      have h' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (h 0 1)
      change ((((!![1, (s.val : ℤ); 0, (p : ℤ)] *
        (!![1, (t.val : ℤ); 0, (p : ℤ)]).adjugate) 0 1 : ℤ) : ZMod p)) = 0 at h'
      rw [Matrix.adjugate_fin_two_of] at h'
      have hst : s - t = 0 := by
        simpa [Matrix.mul_apply, Fin.sum_univ_two, ZMod.natCast_val, sub_eq_add_neg, add_comm] using h'
      exact congrArg some (sub_eq_zero.mp hst)

private theorem primeRep_exists {p : ℕ} (hp : p.Prime) (A : LevelSixDeterminantMatrix p) :
    ∃ t : Option (ZMod p), ∀ i j, (p : ℤ) ∣
      (A.matrix * (levelSixHeckePrimeRepresentative p t).matrix.adjugate) i j := by
  letI : Fact p.Prime := ⟨hp⟩
  let a : ZMod p := A.matrix 0 0
  let b : ZMod p := A.matrix 0 1
  let c : ZMod p := A.matrix 1 0
  let d : ZMod p := A.matrix 1 1
  have hdet : a * d - b * c = 0 := by
    have hh := congrArg (Int.castRingHom (ZMod p)) A.determinant
    rw [Matrix.det_fin_two] at hh
    simpa [a, b, c, d, zmod_prime_cast_self] using hh
  by_cases h₀ : a = 0 ∧ c = 0
  · refine ⟨none, fun i j ↦ (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_⟩
    change (((A.matrix * (!![(p : ℤ), 0; 0, 1]).adjugate) i j : ℤ) : ZMod p) = 0
    rw [Matrix.adjugate_fin_two_of]
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | exact h₀.1 | exact h₀.2
  · obtain ⟨t, ht₀, ht₁⟩ : ∃ t, b = a * t ∧ d = c * t := by
      by_cases ha : a = 0
      · have hc : c ≠ 0 := fun hc ↦ h₀ ⟨ha, hc⟩
        have hb : b = 0 := by
          rw [ha, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at hdet
          exact hdet.resolve_right hc
        exact ⟨d / c, by simp [ha, hb], by field_simp⟩
      · refine ⟨b / a, by field_simp, ?_⟩
        apply mul_left_cancel₀ ha
        field_simp
        simpa only [mul_comm c b] using sub_eq_zero.mp hdet
    refine ⟨some t, fun i j ↦ (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_⟩
    change (((A.matrix * (!![1, (t.val : ℤ); 0, (p : ℤ)]).adjugate) i j : ℤ) : ZMod p) = 0
    rw [Matrix.adjugate_fin_two_of]
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, ZMod.natCast_val]
    · change -(a * t) + b = 0
      rw [ht₀, neg_add_cancel]
    · change -(c * t) + d = 0
      rw [ht₁, neg_add_cancel]

/-- The `p+1` usual Hecke representatives enumerate the full integral level-six
correspondence of prime determinant away from six. -/
noncomputable def levelSixHeckePrimeCosetEquiv {p : ℕ} (hp : p.Prime) (hc : p.Coprime 6) :
    Option (ZMod p) ≃ LevelSixDeterminantCoset p := by
  let f : Option (ZMod p) → LevelSixDeterminantCoset p := fun t ↦
    Quotient.mk'' (levelSixHeckePrimeRepresentative p t)
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro i j h
    have hh : ∃ g : CongruenceSubgroup.Gamma0 6,
        g • levelSixHeckePrimeRepresentative p j = levelSixHeckePrimeRepresentative p i :=
      Quotient.exact h
    exact primeRep_dvd_eq hp i j
      ((LevelSixDeterminantMatrix.leftOrbitRel_iff_dvd hp.pos hc _ _).mp hh)
  · intro x
    obtain ⟨t, ht⟩ := primeRep_exists hp (Quotient.out x)
    have hh := (LevelSixDeterminantMatrix.leftOrbitRel_iff_dvd hp.pos hc _ _).mpr ht
    exact ⟨t, (Quotient.sound hh).symm.trans (Quotient.out_eq x)⟩

@[simp] theorem levelSixHeckePrimeCosetEquiv_apply {p : ℕ} (hp : p.Prime) (hc : p.Coprime 6)
    (t : Option (ZMod p)) : levelSixHeckePrimeCosetEquiv hp hc t =
      Quotient.mk'' (levelSixHeckePrimeRepresentative p t) := by
  unfold levelSixHeckePrimeCosetEquiv
  rfl

end NewmanParity
