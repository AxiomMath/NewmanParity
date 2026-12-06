import NewmanParity.CMOrientedPrimeClasses

/-!
# Principal products of the split prime classes

When the norm of the order generator is `2^a · 3^b`, its principal ideal
is the product of the two corresponding root-zero primes to those powers.
The proof compares actual ideals both on the quotient by `(ω)` and by norm.
-/

open NumberField QuadraticAlgebra
open scoped nonZeroDivisors

namespace NewmanParity

section Products

variable {D : ℕ} (hD : D % 24 = 23) (hsq : Squarefree D)
local notation "R" => 𝓞 (CMField D)
local notation "Ω" => cmOrderOmega D hD hsq
local notation "I" => Ideal.span ({Ω} : Set R)
local notation "P[" n "," m "]" => cmOrientedIdeal D hD hsq n m

private theorem cmOrderOmega_mul_one_sub : Ω * (1 - Ω) = (cmShift D : R) := by
  apply IsFractionRing.injective R (CMField D)
  change (Ω : CMField D) * (1 - (Ω : CMField D)) = _
  rw [map_natCast, coe_cmOrderOmega, mul_sub, mul_one, omega_mul_omega_eq_algebraMap]
  simp

private theorem map_cmOrientedIdeal_zero (n : ℕ) :
    (P[n, 0]).map (Ideal.Quotient.mk I) = Ideal.span {(n : R ⧸ I)} := by
  let q := Ideal.Quotient.mk I
  have hΩ : q Ω = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  rw [cmOrientedIdeal, Int.cast_zero, sub_zero, Ideal.map_span]
  rw [Set.image_insert_eq, Set.image_singleton, hΩ, map_natCast]
  rw [Set.pair_comm, Ideal.span_insert_zero]

/-- The exact ideal factorization of the order generator at norms of the
form `2^a · 3^b`, with the root-zero split direction at both primes. -/
theorem cmOrientedIdeal_pow_mul_pow_eq_span_cmOrderOmega {a b : ℕ}
    (h : cmShift D = 2 ^ a * 3 ^ b) : (P[2, 0]) ^ a * (P[3, 0]) ^ b = I := by
  let q := Ideal.Quotient.mk I
  have hz : (cmShift D : R ⧸ I) = 0 := by
    rw [← map_natCast q, ← cmOrderOmega_mul_one_sub hD hsq, map_mul]
    have hΩ : q Ω = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    rw [hΩ, zero_mul]
  have hmap : ((P[2, 0]) ^ a * (P[3, 0]) ^ b).map q = ⊥ := by
    rw [Ideal.map_mul, Ideal.map_pow, Ideal.map_pow,
      map_cmOrientedIdeal_zero hD hsq 2, map_cmOrientedIdeal_zero hD hsq 3,
      Ideal.span_singleton_pow, Ideal.span_singleton_pow, Ideal.span_singleton_mul_span_singleton]
    have he : (2 : R ⧸ I) ^ a * (3 : R ⧸ I) ^ b = (cmShift D : R ⧸ I) := by
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
        congrArg (fun n : ℕ ↦ (n : R ⧸ I)) h.symm
    change Ideal.span ({(2 : R ⧸ I) ^ a * (3 : R ⧸ I) ^ b} : Set (R ⧸ I)) = ⊥
    rw [he, hz, Ideal.span_singleton_eq_bot]
  have hle : (P[2, 0]) ^ a * (P[3, 0]) ^ b ≤ I := by
    intro x hx
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have hx' := Ideal.mem_map_of_mem q hx
    rw [hmap, Ideal.mem_bot] at hx'
    exact hx'
  have hnormI : Ideal.absNorm I = cmShift D := by
    rw [Ideal.absNorm_span_singleton, cmOrderOmega, algebraNorm_cmOrderEquivRingOfIntegers,
      QuadraticAlgebra.norm_def]
    simp
  have hnormP (n : ℕ) (hn : n = 2 ∨ n = 3) : Ideal.absNorm (P[n, 0]) = n :=
    cmOrientedIdeal_absNorm D n hD hsq 0 (by
      simp [cmShift_zmod_eq_zero_of_eq_two_or_three D n hD hn])
  obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.mpr hle
  have hm := congrArg (Ideal.absNorm : Ideal R →*₀ ℕ) hJ
  rw [map_mul, map_mul, map_pow, map_pow, hnormI, hnormP _ (Or.inl rfl),
    hnormP _ (Or.inr rfl), ← h] at hm
  have hJ1 : Ideal.absNorm J = 1 := by
    have hpos : 0 < cmShift D := by unfold cmShift; omega
    exact Nat.eq_of_mul_eq_mul_left hpos (by simpa only [mul_one] using hm.symm)
  rw [Ideal.absNorm_eq_one_iff.mp hJ1, ← Ideal.one_eq_top, mul_one] at hJ
  exact hJ

/-- The class of the marked ideal. For `n = 2, 3` and `m = 0, 1` in
this residue class of discriminants it is the corresponding split prime. -/
noncomputable def cmSplitPrimeClass (n : ℕ) (hn : 0 < n) (m : ℤ) :
    ClassGroup R := ClassGroup.mk (CMField D) (cmOrientedFractionalIdeal D hD hsq n hn m)

private theorem cmSplitPrimeClass_eq_mk0 (n : ℕ) (hn : 0 < n) (m : ℤ) :
    cmSplitPrimeClass hD hsq n hn m = ClassGroup.mk0
      ⟨P[n, m], mem_nonZeroDivisors_iff_ne_zero.mpr (cmOrientedIdeal_ne_bot D hD hsq n hn m)⟩ := by
  rw [← ClassGroup.mk_mk0 (CMField D)]
  apply congrArg (ClassGroup.mk (CMField D))
  apply Units.ext
  rw [coe_cmOrientedFractionalIdeal]
  rfl

/-- The two split prime classes at two or three are inverses. -/
theorem cmSplitPrimeClass_zero_eq_inv_one (n : ℕ) (hn : 0 < n) (h : n = 2 ∨ n = 3) :
    cmSplitPrimeClass hD hsq n hn 0 = (cmSplitPrimeClass hD hsq n hn 1)⁻¹ := by
  rw [cmSplitPrimeClass_eq_mk0, cmSplitPrimeClass_eq_mk0]
  apply ClassGroup.mk0_eq_mk0_inv_iff.mpr
  exact ⟨(n : R), Nat.cast_ne_zero.mpr hn.ne', cmOrientedIdeal_zero_mul_one D n hD hsq h⟩

/-- The resulting relation in the actual ideal class group. -/
theorem cmSplitPrimeClass_pow_mul_pow_eq_one {a b : ℕ} (h : cmShift D = 2 ^ a * 3 ^ b) :
    cmSplitPrimeClass hD hsq 2 (by decide) 0 ^ a *
      cmSplitPrimeClass hD hsq 3 (by decide) 0 ^ b = 1 := by
  rw [cmSplitPrimeClass_eq_mk0, cmSplitPrimeClass_eq_mk0, ← map_pow, ← map_pow, ← map_mul]
  apply (ClassGroup.mk0_eq_one_iff _).mpr
  change ((P[2, 0]) ^ a * (P[3, 0]) ^ b).IsPrincipal
  rw [cmOrientedIdeal_pow_mul_pow_eq_span_cmOrderOmega hD hsq h]
  infer_instance

/-- The root-zero prime class at two or three is not of order one or two. -/
theorem cmSplitPrimeClass_zero_sq_ne_one (n : ℕ) (hn : 0 < n) (h : n = 2 ∨ n = 3) :
    cmSplitPrimeClass hD hsq n hn 0 ^ 2 ≠ 1 := by
  intro he
  apply cmOrientedFractionalIdeal_class_zero_ne_one D n hD hsq h hn
  change cmSplitPrimeClass hD hsq n hn 0 = cmSplitPrimeClass hD hsq n hn 1
  have hi := cmSplitPrimeClass_zero_eq_inv_one hD hsq n hn h
  rw [pow_two, mul_eq_one_iff_eq_inv, hi] at he
  exact hi.trans (by simpa only [inv_inv] using he)

end Products

end NewmanParity
