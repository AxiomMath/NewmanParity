module

public import Mathlib.Algebra.QuadraticAlgebra.Discriminant
public import Mathlib.NumberTheory.FundamentalDiscriminant
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.RingTheory.Polynomial.RationalRoot
public import Mathlib.Data.ZMod.Basic

/-!
# The quadratic field and its integral model

This file constructs the imaginary quadratic field of discriminant `-D` for the
parameters in Ono's theorem and identifies its ring of integers.  The affine
coordinate `ω` satisfies `ω² - ω + (D + 1)/4 = 0`.
-/

public section

namespace NewmanParity

open NumberField QuadraticAlgebra Polynomial

/-- The constant term in the integral quadratic equation for `(1 + √(-D))/2`.
The formula `D / 4 + 1` agrees with `(D + 1) / 4` for `D ≡ 23 (mod 24)` and is positive
also off this residue class. -/
@[expose] def cmShift (D : ℕ) : ℕ := D / 4 + 1

private theorem four_mul_cmShift (D : ℕ) (hD : D % 24 = 23) : 4 * cmShift D = D + 1 := by
  unfold cmShift
  omega

private theorem six_dvd_cmShift (D : ℕ) (hD : D % 24 = 23) : 6 ∣ cmShift D := by
  refine ⟨D / 24 + 1, ?_⟩
  unfold cmShift
  omega

/-- The quadratic `ℤ`-algebra with generator `(1 + √(-D))/2` for `D ≡ 23 (mod 24)`. -/
abbrev CMOrder (D : ℕ) := QuadraticAlgebra ℤ (-(cmShift D : ℤ)) 1

/-- The quadratic `ℚ`-algebra with generator `(1 + √(-D))/2` for `D ≡ 23 (mod 24)`. -/
abbrev CMField (D : ℕ) := QuadraticAlgebra ℚ (-(cmShift D : ℚ)) 1

instance (D : ℕ) : Fact (∀ r : ℚ, r ^ 2 ≠ -(cmShift D : ℚ) + 1 * r) := by
  refine ⟨fun r hr ↦ ?_⟩
  have hc : (1 : ℚ) ≤ (cmShift D : ℚ) := by
    exact_mod_cast (show 1 ≤ cmShift D by unfold cmShift; omega)
  nlinarith [sq_nonneg (r - 1 / 2)]

example (D : ℕ) : Field (CMField D) := inferInstance

instance (D : ℕ) : NumberField (CMField D) where
  to_charZero := inferInstance
  to_finiteDimensional := Module.Finite.of_basis (QuadraticAlgebra.basis _ _)

/-- The discriminant of the integral model in the residue class of interest. -/
theorem cmOrder_discr (D : ℕ) (hD : D % 24 = 23) :
    QuadraticAlgebra.discr (-(cmShift D : ℤ)) 1 = -(D : ℤ) := by
  have h : 4 * (cmShift D : ℤ) = (D : ℤ) + 1 := by exact_mod_cast four_mul_cmShift D hD
  simp [QuadraticAlgebra.discr_def]
  omega

/-- For eligible squarefree parameters the discriminant `-D` is fundamental. -/
theorem neg_isFundamentalDiscr (D : ℕ) (hD : D % 24 = 23) (hsq : Squarefree D) :
    Int.IsFundamentalDiscr (-(D : ℤ)) := by
  apply Int.isFundamentalDiscr_iff_squarefree.mpr
  exact Or.inl ⟨by omega, by simpa [← Int.squarefree_natAbs] using hsq⟩

/-- The class number of the ring of integers in the imaginary quadratic field. -/
@[expose] noncomputable def cmClassNumber (D : ℕ) : ℕ := NumberField.classNumber (CMField D)

theorem cmClassNumber_pos (D : ℕ) : 0 < cmClassNumber D := NumberField.classNumber_pos _

private def cmOrderIncl (D : ℕ) : CMOrder D →+* CMField D where
  toFun x := ⟨↑x.re, ↑x.im⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' _ _ := by ext <;> simp
  map_mul' _ _ := by ext <;> simp

private theorem cmOrderIncl_injective (D : ℕ) : Function.Injective (cmOrderIncl D) := by
  intro x y h
  exact QuadraticAlgebra.ext (Int.cast_injective (congrArg QuadraticAlgebra.re h))
    (Int.cast_injective (congrArg QuadraticAlgebra.im h))

private theorem sq_mod_four (z : ℤ) : z ^ 2 % 4 = z % 2 := by
  rw [pow_two, Int.mul_emod]
  have h0 : 0 ≤ z % 4 := Int.emod_nonneg _ (by decide)
  have h4 : z % 4 < 4 := Int.emod_lt_of_pos _ (by decide)
  interval_cases h : z % 4 <;> norm_num <;> omega

private theorem rat_int_of_squarefree_mul_sq (D : ℕ) (hD : Squarefree D)
    {y : ℚ} {z : ℤ} (h : (D : ℚ) * y ^ 2 = z) : ∃ k : ℤ, (k : ℚ) = y := by
  have hs : IsSquare (↑((D : ℤ) * z) : ℚ) := by
    refine ⟨(D : ℚ) * y, ?_⟩
    push_cast
    rw [← h]
    ring
  obtain ⟨k, hk⟩ := (Int.squarefree_natCast.mpr hD).dvd_of_isSquare_mul
    (Rat.isSquare_intCast_iff.mp hs)
  have hkQ : (z : ℚ) = D * (k : ℚ) := by exact_mod_cast hk
  have hDn : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne_zero
  have hsq : y ^ 2 = (k : ℚ) := mul_left_cancel₀ hDn (h.trans hkQ)
  obtain ⟨u, hu⟩ := Rat.isSquare_intCast_iff.mp (show IsSquare (k : ℚ) from ⟨y, by rw [← sq, hsq]⟩)
  have huQ : (k : ℚ) = (u : ℚ) ^ 2 := by rw [pow_two]; exact_mod_cast hu
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hsq.trans huQ) with he | he
  · exact ⟨u, he.symm⟩
  · exact ⟨-u, by simpa using he.symm⟩

private theorem exists_int_trace_norm (D : ℕ) {z : CMField D} (hz : IsIntegral ℤ z) :
    ∃ T N : ℤ, (T : ℚ) = QuadraticAlgebra.trace z ∧ (N : ℚ) = QuadraticAlgebra.norm z := by
  have hz' : IsIntegral ℤ (star z) := hz.map (starRingEnd (CMField D)).toIntAlgHom
  have htrace : IsIntegral ℤ (algebraMap ℚ (CMField D) (QuadraticAlgebra.trace z)) := by
    rw [algebraMap_trace_eq_add_star]
    exact hz.add hz'
  have hnorm : IsIntegral ℤ (algebraMap ℚ (CMField D) (QuadraticAlgebra.norm z)) := by
    rw [algebraMap_norm_eq_mul_star]
    exact hz.mul hz'
  have int_of_rat (r : ℚ) (hr : IsIntegral ℤ (algebraMap ℚ (CMField D) r)) :
      ∃ n : ℤ, (n : ℚ) = r := by
    obtain ⟨n, hn⟩ := hr.mem_range_ratCast_iff.mp ⟨r, rfl⟩
    exact ⟨n, (algebraMap ℚ (CMField D)).injective (by simpa using hn)⟩
  obtain ⟨T, hT⟩ := int_of_rat _ htrace
  obtain ⟨N, hN⟩ := int_of_rat _ hnorm
  exact ⟨T, N, hT, hN⟩

private theorem cmOrderIncl_surjOn_integral (D : ℕ) (hD : D % 24 = 23)
    (hsq : Squarefree D) {z : CMField D} (hz : IsIntegral ℤ z) :
    ∃ x : CMOrder D, cmOrderIncl D x = z := by
  obtain ⟨T, N, hT, hN⟩ := exists_int_trace_norm D hz
  have hc : 4 * (cmShift D : ℚ) = (D : ℚ) + 1 := by exact_mod_cast four_mul_cmShift D hD
  simp only [trace_def, norm_def, one_mul, neg_mul, sub_neg_eq_add] at hT hN
  have hy2 : (D : ℚ) * z.im ^ 2 = ((4 * N - T ^ 2 : ℤ) : ℚ) := by
    push_cast
    calc
      (D : ℚ) * z.im ^ 2 = (4 * (cmShift D : ℚ) - 1) * z.im ^ 2 := by
        rw [hc, add_sub_cancel_right]
      _ = 4 * (N : ℚ) - (T : ℚ) ^ 2 := by rw [hT, hN]; ring
  obtain ⟨y, hy⟩ := rat_int_of_squarefree_mul_sq D hsq hy2
  have hrel : 4 * N = T ^ 2 + (D : ℤ) * y ^ 2 := by
    have heq : (D : ℤ) * y ^ 2 = 4 * N - T ^ 2 := by rw [← hy] at hy2; exact_mod_cast hy2
    linarith
  have hModD : (D : ℤ) % 4 = 3 := by omega
  have hrel4 := congrArg (· % (4 : ℤ)) hrel
  rw [Int.add_emod, Int.mul_emod (D : ℤ), hModD, sq_mod_four, sq_mod_four] at hrel4
  have hN4 : (4 * N) % 4 = 0 := by omega
  rw [hN4] at hrel4
  have hyT : (T - y) % 2 = 0 := by omega
  refine ⟨⟨(T - y) / 2, y⟩, QuadraticAlgebra.ext ?_ hy⟩
  have hk : (((T - y) / 2 : ℤ) : ℚ) * 2 = (T : ℚ) - y := by
    exact_mod_cast (show (T - y) / 2 * 2 = T - y by omega)
  change (((T - y) / 2 : ℤ) : ℚ) = z.re
  rw [hy, hT] at hk
  linarith

/-- For a squarefree eligible `D`, the integral model is the full ring of integers. -/
noncomputable def cmOrderEquivRingOfIntegers (D : ℕ) (hD : D % 24 = 23) (hsq : Squarefree D) :
    CMOrder D ≃+* NumberField.RingOfIntegers (CMField D) := by
  have hi (x : CMOrder D) : IsIntegral ℤ (cmOrderIncl D x) := by
    let : Module.Finite ℤ (CMOrder D) := Module.Finite.of_basis (QuadraticAlgebra.basis _ _)
    exact (Algebra.IsIntegral.isIntegral (R := ℤ) x).map (cmOrderIncl D).toIntAlgHom
  let f : CMOrder D →+* NumberField.RingOfIntegers (CMField D) :=
    { toFun := fun x ↦ ⟨cmOrderIncl D x, hi x⟩
      map_zero' := Subtype.ext (map_zero (cmOrderIncl D))
      map_one' := Subtype.ext (map_one (cmOrderIncl D))
      map_add' := fun x y ↦ Subtype.ext (map_add (cmOrderIncl D) x y)
      map_mul' := fun x y ↦ Subtype.ext (map_mul (cmOrderIncl D) x y) }
  exact RingEquiv.ofBijective f ⟨fun _ _ h ↦ cmOrderIncl_injective D (congrArg Subtype.val h),
    fun z ↦ (cmOrderIncl_surjOn_integral D hD hsq z.2).imp fun _ h ↦ Subtype.ext h⟩

/-- The full-order isomorphism sends each integral coordinate to its rational cast. -/
theorem cmOrderEquivRingOfIntegers_coe (D : ℕ) (hD : D % 24 = 23) (hsq : Squarefree D)
    (x : CMOrder D) :
    (cmOrderEquivRingOfIntegers D hD hsq x : CMField D) = ⟨↑x.re, ↑x.im⟩ := by
  unfold cmOrderEquivRingOfIntegers
  rfl

/-- The field is the quadratic extension obtained by adjoining an element of square `-D`. -/
noncomputable def cmFieldEquivSqrt (D : ℕ) (hD : D % 24 = 23) :
    QuadraticAlgebra ℚ (-(D : ℚ)) 0 ≃ₐ[ℚ] CMField D := by
  have hc : 4 * (cmShift D : ℚ) = (D : ℚ) + 1 := by exact_mod_cast four_mul_cmShift D hD
  let u : ℚˣ := Units.mk0 2 (by norm_num)
  apply QuadraticAlgebra.changeGeneratorEquiv (-(cmShift D : ℚ)) 1 u (-1)
  · dsimp [u]
    linarith
  · norm_num [u]

/-- The only units in the integral model are `1` and `-1`. -/
theorem cmOrder_isUnit_iff (D : ℕ) (hD : D % 24 = 23) (z : CMOrder D) :
    IsUnit z ↔ z = 1 ∨ z = -1 := by
  refine ⟨fun hz ↦ ?_, ?_⟩
  · have hn := QuadraticAlgebra.isUnit_iff_norm_isUnit.mp hz
    have hb : QuadraticAlgebra.norm z ≤ 1 := by
      rcases Int.isUnit_iff.mp hn with h | h <;> omega
    have h23 : (23 : ℤ) ≤ D := by omega
    have hc : 4 * (cmShift D : ℤ) = (D : ℤ) + 1 := by exact_mod_cast four_mul_cmShift D hD
    have hform : 4 * QuadraticAlgebra.norm z = (2 * z.re + z.im) ^ 2 + (D : ℤ) * z.im ^ 2 := by
      simp only [QuadraticAlgebra.norm_def, one_mul, neg_mul, sub_neg_eq_add]
      linear_combination (z.im ^ 2) * hc
    have him : z.im = 0 := by
      by_contra h
      have hs : 1 ≤ z.im ^ 2 := by
        rcases lt_or_gt_of_ne h with hh | hh
        · nlinarith [show z.im ≤ -1 by omega]
        · nlinarith [show 1 ≤ z.im by omega]
      have hm : 0 ≤ (D : ℤ) * (z.im ^ 2 - 1) := mul_nonneg (by omega) (by omega)
      nlinarith [sq_nonneg (2 * z.re + z.im)]
    have hnr : QuadraticAlgebra.norm z = z.re ^ 2 := by
      simp [QuadraticAlgebra.norm_def, him, sq]
    have hr : z.re ^ 2 = 1 := by
      rcases Int.isUnit_iff.mp hn with h | h
      · exact hnr.symm.trans h
      · nlinarith [sq_nonneg z.re]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hr.trans (show (1 : ℤ) ^ 2 = 1 by norm_num).symm)
      with h | h
    · exact Or.inl (QuadraticAlgebra.ext h him)
    · exact Or.inr (QuadraticAlgebra.ext h him)
  · rintro (rfl | rfl) <;> simp

/-- For the maximal order, all units are `1` and `-1`. -/
theorem cmRingOfIntegers_isUnit_iff (D : ℕ) (hD : D % 24 = 23) (hsq : Squarefree D)
    (z : NumberField.RingOfIntegers (CMField D)) : IsUnit z ↔ z = 1 ∨ z = -1 := by
  let e := cmOrderEquivRingOfIntegers D hD hsq
  constructor
  · intro hz
    rcases (cmOrder_isUnit_iff D hD (e.symm z)).mp (hz.map e.symm.toRingHom) with h | h
    · exact Or.inl (by simpa using congrArg e h)
    · exact Or.inr (by simpa using congrArg e h)
  · rintro (rfl | rfl) <;> simp

private def cmSplitMap (D p : ℕ) (hp : p ∣ cmShift D) : CMOrder D →+* ZMod p × ZMod p where
  toFun z := (z.re, (z.re : ZMod p) + z.im)
  map_zero' := by simp
  map_one' := by simp
  map_add' _ _ := by
    apply Prod.ext
    · simp
    · simp
      ring
  map_mul' x y := by
    have hp' : (cmShift D : ZMod p) = 0 := by
      have hh : (p : ℤ) ∣ (cmShift D : ℤ) := by exact_mod_cast hp
      simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hh
    apply Prod.ext
    · simp [hp']
    · simp [hp']
      ring

private theorem cmSplitMap_surjective (D p : ℕ) (hp : p ∣ cmShift D) :
    Function.Surjective (cmSplitMap D p hp) := by
  rintro ⟨x, y⟩
  obtain ⟨a, ha⟩ := ZMod.intCast_surjective x
  obtain ⟨b, hb⟩ := ZMod.intCast_surjective (y - x)
  exact ⟨⟨a, b⟩, by simp [cmSplitMap, ha, hb]⟩

private theorem cmSplitMap_ker (D p : ℕ) (hp : p ∣ cmShift D) :
    RingHom.ker (cmSplitMap D p hp) = Ideal.span {(p : CMOrder D)} := by
  ext z
  rw [RingHom.mem_ker, Ideal.mem_span_singleton]
  constructor
  · intro h
    have hre : (z.re : ZMod p) = 0 := congrArg Prod.fst h
    have him : (z.im : ZMod p) = 0 := by
      have he := congrArg Prod.snd h
      change (z.re : ZMod p) + z.im = 0 at he
      simpa [hre] using he
    obtain ⟨a, ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hre
    obtain ⟨b, hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp him
    refine ⟨⟨a, b⟩, QuadraticAlgebra.ext ?_ ?_⟩
    · simpa using ha
    · simpa using hb
  · rintro ⟨x, rfl⟩
    rw [map_mul, map_natCast, show (p : ZMod p × ZMod p) = 0 by ext <;> simp, zero_mul]

/-- Reduction of the integral model at `2` or `3` splits as the product of two prime fields.
The two maps specialize the generator to `0` and `1`, respectively. -/
noncomputable def cmOrderQuotientEquiv (D p : ℕ) (hD : D % 24 = 23) (hp : p = 2 ∨ p = 3) :
    CMOrder D ⧸ Ideal.span {(p : CMOrder D)} ≃+* ZMod p × ZMod p := by
  have hp' : p ∣ cmShift D := dvd_trans (by rcases hp with rfl | rfl <;> decide : p ∣ 6)
    (six_dvd_cmShift D hD)
  rw [← cmSplitMap_ker D p hp']
  exact RingHom.quotientKerEquivOfSurjective (cmSplitMap_surjective D p hp')

private theorem cmOrder_trace (D : ℕ) (x : CMOrder D) :
    Algebra.trace ℤ (CMOrder D) x = 2 * x.re + x.im := by
  rw [Algebra.trace_eq_matrix_trace (QuadraticAlgebra.basis (-(cmShift D : ℤ)) 1),
    Matrix.trace_fin_two, Algebra.leftMulMatrix_apply]
  simp only [LinearMap.toMatrix_apply, QuadraticAlgebra.basis_apply_zero,
    QuadraticAlgebra.basis_apply_one]
  change (x * 1).re + (x * QuadraticAlgebra.omega).im = _
  simp [two_mul, add_assoc]

/-- The discriminant of the number field (using the full integral basis) is `-D`. -/
theorem cmField_discr (D : ℕ) (hD : D % 24 = 23) (hsq : Squarefree D) :
    NumberField.discr (CMField D) = -(D : ℤ) := by
  let b := QuadraticAlgebra.basis (-(cmShift D : ℤ)) 1
  let e := (cmOrderEquivRingOfIntegers D hD hsq).toIntAlgEquiv
  rw [← NumberField.discr_eq_discr _ (b.map e.toLinearEquiv)]
  change Algebra.discr ℤ (e ∘ b) = _
  rw [← Algebra.discr_eq_discr_of_algEquiv b e,
    Algebra.discr_def, Matrix.det_fin_two]
  simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply, b,
    QuadraticAlgebra.basis_apply_zero, QuadraticAlgebra.basis_apply_one, cmOrder_trace]
  have hc : 4 * (cmShift D : ℤ) = (D : ℤ) + 1 := by exact_mod_cast four_mul_cmShift D hD
  simp
  linarith

end NewmanParity
