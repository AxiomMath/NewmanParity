module

public import NewmanParity.CMArithmetic
public import NewmanParity.LatticeIndexBound
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# A bound on the quadratic class number

Minkowski's theorem supplies an integral ideal of norm at most `2 * √D / π`
in each ideal class. Counting these ideals as sublattices of the integral
basis gives `h(-D) ≤ ⌊2 * √D / 3⌋₊²`. This gives the strict bound needed for
the prime case, without counting reduced quadratic forms.
-/

public section

namespace NewmanParity

open scoped nonZeroDivisors
open NumberField

private def cmOrderAddEquiv (D : ℕ) : CMOrder D ≃+ ℤ × ℤ where
  toFun z := (z.re, z.im)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

private theorem cmField_finrank (D : ℕ) : Module.finrank ℚ (CMField D) = 2 := by
  simpa using Module.finrank_eq_card_basis (QuadraticAlgebra.basis (-(cmShift D : ℚ)) 1)

private theorem exists_cm_ideal_small (D : ℕ) (hD : D % 24 = 23) (hsq : Squarefree D)
    (C : ClassGroup (𝓞 (CMField D))) :
    ∃ I : (Ideal (𝓞 (CMField D)))⁰, ClassGroup.mk0 I = C ∧
      (Ideal.absNorm (I : Ideal (𝓞 (CMField D))) : ℝ) ≤ 2 * Real.sqrt D / 3 := by
  obtain ⟨I, hI, hb⟩ := NumberField.exists_ideal_in_class_of_norm_le C
  refine ⟨I, hI, hb.trans ?_⟩
  have hplaces := InfinitePlace.card_add_two_mul_card_eq_rank (CMField D)
  unfold minkowskiNormBound
  rw [cmField_finrank] at hplaces ⊢
  have hc : InfinitePlace.nrComplexPlaces (CMField D) ≤ 1 := by omega
  have hD0 : 0 ≤ (D : ℝ) := Nat.cast_nonneg _
  have hs : 0 ≤ Real.sqrt (D : ℝ) := Real.sqrt_nonneg _
  have hp0 : 0 < Real.pi := Real.pi_pos
  have hp : (4 / Real.pi : ℝ) ≤ 4 / 3 := by
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) Real.pi_gt_three.le
  have hp1 : (1 : ℝ) ≤ 4 / Real.pi := (le_div_iff₀ hp0).mpr (by simpa using Real.pi_lt_four.le)
  have hpow : (4 / Real.pi : ℝ) ^ InfinitePlace.nrComplexPlaces (CMField D) ≤ 4 / 3 :=
    (pow_le_pow_right₀ hp1 hc).trans (by simpa using hp)
  simp only [cmField_discr D hD hsq, Int.cast_neg, abs_neg, Int.cast_natCast, abs_of_nonneg hD0]
  calc
    _ ≤ (4 / 3 : ℝ) * ((2 : ℕ).factorial / (2 : ℝ) ^ (2 : ℕ) * Real.sqrt D) :=
      mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = 2 * Real.sqrt D / 3 := by ring_nf

/-- A lattice-index upper bound for the class number of discriminant `-D`. -/
theorem cmClassNumber_le_floor_sq (D : ℕ) (hD : D % 24 = 23) (hsq : Squarefree D) :
    cmClassNumber D ≤ ⌊2 * Real.sqrt D / 3⌋₊ ^ 2 := by
  classical
  let N := ⌊2 * Real.sqrt D / 3⌋₊
  let e := (cmOrderEquivRingOfIntegers D hD hsq).symm.toAddEquiv.trans (cmOrderAddEquiv D)
  choose I hI hb using exists_cm_ideal_small D hD hsq
  let H (C : ClassGroup (𝓞 (CMField D))) :=
    (I C : Ideal (𝓞 (CMField D))).toAddSubgroup.map e.toAddMonoidHom
  have hnorm (C : ClassGroup (𝓞 (CMField D))) : (H C).index =
      Ideal.absNorm (I C : Ideal (𝓞 (CMField D))) := by
    exact ((I C : Ideal (𝓞 (CMField D))).toAddSubgroup.index_map_equiv e).trans
      (Ideal.absNorm_eq_index _).symm
  let f (C : ClassGroup (𝓞 (CMField D))) :
      {H : AddSubgroup (ℤ × ℤ) // 0 < H.index ∧ H.index ≤ N} :=
    ⟨H C, by rw [hnorm]; exact Nat.pos_of_ne_zero (Ideal.absNorm_ne_zero_of_nonZeroDivisors _),
      by rw [hnorm]; exact Nat.le_floor (hb C)⟩
  have hf : Function.Injective f := by
    intro C E he
    have hH : H C = H E := congrArg Subtype.val he
    have hsub := AddSubgroup.map_injective e.injective hH
    have hideal : I C = I E := Subtype.ext (Ideal.ext fun x ↦ by
      change x ∈ (I C : Ideal (𝓞 (CMField D))).toAddSubgroup ↔
        x ∈ (I E : Ideal (𝓞 (CMField D))).toAddSubgroup
      rw [hsub])
    rw [← hI C, ← hI E, hideal]
  have hcard := Nat.card_le_card_of_injective (latticeIndexEmbedding N ∘ f)
    ((latticeIndexEmbedding N).injective.comp hf)
  simpa [cmClassNumber, NumberField.classNumber, Nat.card_eq_fintype_card, Fintype.card_prod,
    pow_two, N] using hcard

/-- For squarefree `D ≡ 23 (mod 24)`, the class number satisfies `2 h(-D) + 1 < D`. -/
theorem two_mul_cmClassNumber_add_one_lt (D : ℕ) (hD : D % 24 = 23) (hsq : Squarefree D) :
    2 * cmClassNumber D + 1 < D := by
  let N := ⌊2 * Real.sqrt D / 3⌋₊
  have hN : (N : ℝ) ≤ 2 * Real.sqrt D / 3 := Nat.floor_le (by positivity)
  have hs : (N : ℝ) ^ 2 ≤ (2 * Real.sqrt (D : ℝ) / 3) ^ 2 := by
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hN _
  have hsqrt : (Real.sqrt (D : ℝ)) ^ 2 = D := Real.sq_sqrt (Nat.cast_nonneg _)
  have hD23 : (23 : ℝ) ≤ D := by exact_mod_cast (show 23 ≤ D by omega)
  have hclass : (cmClassNumber D : ℝ) ≤ (N : ℝ) ^ 2 := by
    exact_mod_cast cmClassNumber_le_floor_sq D hD hsq
  have hbound : (2 : ℝ) * cmClassNumber D + 1 < D := by
    nlinarith
  exact_mod_cast hbound

/-- The class-number bound in Ono's prime case. -/
theorem two_mul_cmClassNumber_add_one_lt_of_prime (D : ℕ) (hD : D % 24 = 23)
    (hp : D.Prime) : 2 * cmClassNumber D + 1 < D :=
  two_mul_cmClassNumber_add_one_lt D hD hp.squarefree

end NewmanParity
