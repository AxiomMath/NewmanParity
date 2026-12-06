import NewmanParity.CMPrimeIdealAction
import NewmanParity.CMPrimeNorm

/-!
# The two horizontal prime directions have different classes

The two oriented prime ideals multiply to `(n)`. If their classes coincided,
the square of either prime would be principal of norm `n²`. The small-norm
calculation forces its generator to be `±n`, contradicting primality of the
other prime and the two different specializations of the order generator.
-/

open NumberField QuadraticAlgebra
open scoped nonZeroDivisors Pointwise

namespace NewmanParity

/-- The integral order equation has precisely the two split residues at two and three. -/
theorem cmShift_zmod_eq_zero_of_eq_two_or_three (D n : ℕ) (hD : D % 24 = 23)
    (hn : n = 2 ∨ n = 3) : (cmShift D : ZMod n) = 0 := by
  have hn6 : n ∣ 6 := by rcases hn with rfl | rfl <;> decide
  have h6 : (6 : ℤ) ∣ (cmShift D : ℤ) := by
    refine ⟨(D / 24 : ℤ) + 1, ?_⟩
    unfold cmShift
    omega
  have he : (n : ℤ) ∣ (cmShift D : ℤ) := (Int.natCast_dvd_natCast.mpr hn6).trans h6
  simpa only [Int.cast_natCast] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr he

private theorem cmOmega_mul_sub_one (D : ℕ) (hD : D % 24 = 23) (hsq : Squarefree D) :
    cmOrderOmega D hD hsq * (cmOrderOmega D hD hsq - 1) = -(cmShift D : 𝓞 (CMField D)) := by
  apply IsFractionRing.injective (𝓞 (CMField D)) (CMField D)
  change (cmOrderOmega D hD hsq : CMField D) * ((cmOrderOmega D hD hsq : CMField D) - 1) = _
  rw [map_neg, map_natCast, coe_cmOrderOmega, mul_sub, mul_one, omega_mul_omega_eq_algebraMap]
  simp

/-- The product of the two actual evaluation ideals is the scalar ideal `(n)`. -/
theorem cmOrientedIdeal_zero_mul_one (D n : ℕ) (hD : D % 24 = 23) (hsq : Squarefree D)
    (hn : n = 2 ∨ n = 3) :
    cmOrientedIdeal D hD hsq n 0 * cmOrientedIdeal D hD hsq n 1 =
      Ideal.span {(n : 𝓞 (CMField D))} := by
  let Ω := cmOrderOmega D hD hsq
  let P := cmOrientedIdeal D hD hsq n 0
  let Q := cmOrientedIdeal D hD hsq n 1
  have hP : P = Ideal.span {(n : 𝓞 (CMField D)), Ω} := by
    change cmOrientedIdeal D hD hsq n 0 = _
    rw [cmOrientedIdeal, Int.cast_zero, sub_zero]
  have hQ : Q = Ideal.span {(n : 𝓞 (CMField D)), Ω - 1} := by
    change cmOrientedIdeal D hD hsq n 1 = _
    rw [cmOrientedIdeal, Int.cast_one]
  have hnShift : (n : ℤ) ∣ (cmShift D : ℤ) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simpa only [Int.cast_natCast] using cmShift_zmod_eq_zero_of_eq_two_or_three D n hD hn
  change P * Q = _
  apply le_antisymm
  · rw [hP, hQ, Ideal.span_mul_span]
    apply Ideal.span_le.mpr
    intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_mul.mp hz
    change x * y ∈ (Ideal.span {(n : 𝓞 (CMField D))} : Ideal _)
    rw [Ideal.mem_span_singleton]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact dvd_mul_right _ _
    · exact dvd_mul_right _ _
    · exact dvd_mul_left _ _
    · have he : Ω * (Ω - 1) = -(cmShift D : 𝓞 (CMField D)) := cmOmega_mul_sub_one D hD hsq
      rw [he]
      obtain ⟨k, hk⟩ := hnShift
      have hk' := congrArg (fun z : ℤ ↦ (z : 𝓞 (CMField D))) hk
      push_cast at hk'
      exact dvd_neg.mpr ⟨k, hk'⟩
  · apply Ideal.span_le.mpr
    intro z hz
    obtain rfl := Set.mem_singleton_iff.mp hz
    have hΩ : Ω ∈ P := hP ▸ Ideal.subset_span (by simp)
    have hΩ' : Ω - 1 ∈ Q := hQ ▸ Ideal.subset_span (by simp)
    have hnP : (n : 𝓞 (CMField D)) ∈ P := hP ▸ Ideal.subset_span (by simp)
    have hnQ : (n : 𝓞 (CMField D)) ∈ Q := hQ ▸ Ideal.subset_span (by simp)
    have he : Ω * (n : 𝓞 (CMField D)) - (n : 𝓞 (CMField D)) * (Ω - 1) = n := by ring
    rw [← he]
    exact (P * Q).sub_mem (Ideal.mul_mem_mul hΩ hnQ) (Ideal.mul_mem_mul hnP hΩ')

/-- Each of the oriented primes has absolute norm equal to its rational prime. -/
theorem cmOrientedIdeal_absNorm (D n : ℕ) (hD : D % 24 = 23) (hsq : Squarefree D)
    (m : ℤ) (hm : (m : ZMod n) ^ 2 - m + (cmShift D : ZMod n) = 0) :
    Ideal.absNorm (cmOrientedIdeal D hD hsq n m) = n := by
  obtain ⟨ρ, _, hρ, hP⟩ := cmOrientedIdeal_eq_ker D hD hsq n m hm
  rw [Ideal.absNorm_eq_index, hP]
  change Nat.card (𝓞 (CMField D) ⧸ RingHom.ker ρ) = n
  rw [Nat.card_congr (ρ.quotientKerEquivOfSurjective hρ).toEquiv, Nat.card_zmod]

private theorem cmAlgebraNorm_nonnegative {D : ℕ} (hD : D % 24 = 23) (hsq : Squarefree D)
    (a : 𝓞 (CMField D)) : 0 ≤ Algebra.norm ℤ a := by
  obtain ⟨x, rfl⟩ := (cmOrderEquivRingOfIntegers D hD hsq).surjective a
  rw [algebraNorm_cmOrderEquivRingOfIntegers, QuadraticAlgebra.norm_def]
  have hshift : 4 * (cmShift D : ℤ) = (D : ℤ) + 1 := by
    unfold cmShift
    omega
  have hxy : 0 ≤ (D : ℤ) * x.im ^ 2 := mul_nonneg (Int.natCast_nonneg D) (sq_nonneg _)
  nlinarith [sq_nonneg (2 * x.re + x.im), congrArg (fun k : ℤ ↦ k * x.im ^ 2) hshift]

/-- The two prime directions above either two or three have different classes. -/
theorem cmOrientedFractionalIdeal_class_zero_ne_one (D n : ℕ) (hD : D % 24 = 23)
    (hsq : Squarefree D) (hn : n = 2 ∨ n = 3) (hpos : 0 < n) :
    ClassGroup.mk (CMField D) (cmOrientedFractionalIdeal D hD hsq n hpos 0) ≠
    ClassGroup.mk (CMField D) (cmOrientedFractionalIdeal D hD hsq n hpos 1) := by
  intro he
  let R := 𝓞 (CMField D)
  let P := cmOrientedIdeal D hD hsq n 0
  let Q := cmOrientedIdeal D hD hsq n 1
  have hP : P ∈ (Ideal R)⁰ := mem_nonZeroDivisors_iff_ne_zero.mpr
    (cmOrientedIdeal_ne_bot D hD hsq n hpos 0)
  have hQ : Q ∈ (Ideal R)⁰ := mem_nonZeroDivisors_iff_ne_zero.mpr
    (cmOrientedIdeal_ne_bot D hD hsq n hpos 1)
  let P₀ : (Ideal R)⁰ := ⟨P, hP⟩
  let Q₀ : (Ideal R)⁰ := ⟨Q, hQ⟩
  have hclass : ClassGroup.mk0 P₀ = ClassGroup.mk0 Q₀ := by
    rw [← ClassGroup.mk_mk0 (CMField D) P₀, ← ClassGroup.mk_mk0 (CMField D) Q₀]
    exact he
  have hprod : P * Q = Ideal.span {(n : R)} := cmOrientedIdeal_zero_mul_one D n hD hsq hn
  have hinv : ClassGroup.mk0 P₀ = (ClassGroup.mk0 Q₀)⁻¹ :=
    (ClassGroup.mk0_eq_mk0_inv_iff).mpr
      ⟨(n : R), Nat.cast_ne_zero.mpr hpos.ne', hprod⟩
  have hs : ClassGroup.mk0 P₀ ^ 2 = 1 := by
    calc
      ClassGroup.mk0 P₀ ^ 2 = ClassGroup.mk0 P₀ * ClassGroup.mk0 P₀ := pow_two _
      _ = (ClassGroup.mk0 Q₀)⁻¹ * ClassGroup.mk0 P₀ :=
        congrArg (· * ClassGroup.mk0 P₀) hinv
      _ = 1 := by rw [hclass, inv_mul_cancel]
  let : (P ^ 2).IsPrincipal := (ClassGroup.mk0_pow_eq_one_iff hP 2).mp hs
  obtain ⟨a, ha⟩ := Submodule.IsPrincipal.principal (P ^ 2)
  change P ^ 2 = Ideal.span {a} at ha
  have hshift := cmShift_zmod_eq_zero_of_eq_two_or_three D n hD hn
  have hroot0 : ((0 : ℤ) : ZMod n) ^ 2 - ((0 : ℤ) : ZMod n) + (cmShift D : ZMod n) = 0 := by
    simp [hshift]
  have hroot1 : ((1 : ℤ) : ZMod n) ^ 2 - ((1 : ℤ) : ZMod n) + (cmShift D : ZMod n) = 0 := by
    simp [hshift]
  have hN : (Algebra.norm ℤ a).natAbs = n ^ 2 := by
    rw [← Ideal.absNorm_span_singleton, ← ha, map_pow, cmOrientedIdeal_absNorm D n hD hsq 0 hroot0]
  have hnorm : Algebra.norm ℤ a = (n : ℤ) ^ 2 := by
    rw [← Int.natAbs_of_nonneg (cmAlgebraNorm_nonnegative hD hsq a), hN, Nat.cast_pow]
  have heq : Ideal.span {a} = Ideal.span {(n : R)} := by
    rcases cm_eq_intCast_or_neg_of_algebraNorm_eq_small_square hD hsq hn a hnorm with rfl | rfl
    · rfl
    · ext x
      simp only [Ideal.mem_span_singleton, neg_dvd]
  let Ω := cmOrderOmega D hD hsq
  have hΩP : Ω ∈ P := by
    change Ω ∈ cmOrientedIdeal D hD hsq n 0
    rw [cmOrientedIdeal, Int.cast_zero, sub_zero]
    exact Ideal.subset_span (by simp [Ω])
  have hΩsq : Ω * Ω ∈ P ^ 2 := by rw [pow_two]; exact Ideal.mul_mem_mul hΩP hΩP
  rw [ha, heq, ← hprod] at hΩsq
  have hΩsqQ : Ω * Ω ∈ Q := (Ideal.mul_le_right : P * Q ≤ Q) hΩsq
  obtain ⟨ρ, hρ, _, hker⟩ := cmOrientedIdeal_eq_ker D hD hsq n 1 hroot1
  have hz : ρ (Ω * Ω) = 0 := RingHom.mem_ker.mp (hker ▸ hΩsqQ)
  change ρ (cmOrderEquivRingOfIntegers D hD hsq ω *
    cmOrderEquivRingOfIntegers D hD hsq ω) = 0 at hz
  have h1 : (1 : ZMod n) ≠ 0 := by rcases hn with rfl | rfl <;> decide
  apply h1
  simpa only [map_mul, hρ, re_omega, im_omega, Int.cast_zero, Int.cast_one,
    one_mul, mul_one, zero_add] using hz

end NewmanParity
