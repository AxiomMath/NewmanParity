module

public import NewmanParity.LevelSixIdealClasses
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.FieldSimp

/-!
# The selected cyclic kernel and CM period rescaling

The element `1/n` modulo `ℤτ + ℤ` has order `n`. If `n` divides the leading
coefficient of the form then the selected cyclic subgroup is stable under
the embedded order generator, which acts on it as `(b+1)/2`. Rescaling
the enlarged lattice gives the normalized CM point `nτ`.
-/

public section

open UpperHalfPlane

namespace NewmanParity

/-- For an integral factor of the leading coefficient, change the periods
from `(τ,1)` to `(nτ,1)`. The discriminant is unchanged. -/
def PositiveCMForm.scalePeriods {D : ℕ} (Q : PositiveCMForm D) (n : ℤ) (hn : 0 < n)
    (hdiv : n ∣ Q.a) : PositiveCMForm D := by
  have ha := Int.ediv_mul_cancel hdiv
  exact
    { a := Q.a / n
      b := Q.b
      c := n * Q.c
      a_pos := pos_of_mul_pos_left (ha.symm ▸ Q.a_pos) hn.le
      disc := by linear_combination Q.disc - 4 * Q.c * ha }

/-- A degeneracy preserves the middle form coefficient. -/
theorem PositiveCMForm.scalePeriods_b {D : ℕ} (Q : PositiveCMForm D) (n : ℤ) (hn : 0 < n)
    (hdiv : n ∣ Q.a) : (Q.scalePeriods n hn hdiv).b = Q.b := by
  rw [PositiveCMForm.scalePeriods]

/-- The leading coefficient of the degenerate form is divided by the level. -/
theorem PositiveCMForm.scalePeriods_a {D : ℕ} (Q : PositiveCMForm D) (n : ℤ) (hn : 0 < n)
    (hdiv : n ∣ Q.a) : (Q.scalePeriods n hn hdiv).a = Q.a / n := by
  rw [PositiveCMForm.scalePeriods]

/-- The form with divided leading coefficient has the indicated scaled
period ratio. -/
theorem PositiveCMForm.point_scalePeriods {D : ℕ} (Q : PositiveCMForm D) (hd : 0 < D)
    (n : ℤ) (hn : 0 < n) (hdiv : n ∣ Q.a) :
    ((Q.scalePeriods n hn hdiv).point hd : ℂ) = (n : ℂ) * (Q.point hd : ℂ) := by
  let z : ℍ := ⟨(n : ℂ) * (Q.point hd : ℂ), by
    simp only [Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul, add_zero]
    exact mul_pos (by exact_mod_cast hn) (Q.point hd).im_pos⟩
  let R := Q.scalePeriods n hn hdiv
  have ha : ((Q.a / n : ℤ) : ℂ) * (n : ℂ) = (Q.a : ℂ) := by
    exact_mod_cast Int.ediv_mul_cancel hdiv
  have hp : (R.a : ℂ) * (z : ℂ) ^ 2 + (R.b : ℂ) * (z : ℂ) + (R.c : ℂ) = 0 := by
    change ((Q.a / n : ℤ) : ℂ) * ((n : ℂ) * (Q.point hd : ℂ)) ^ 2 +
      (Q.b : ℂ) * ((n : ℂ) * (Q.point hd : ℂ)) + ((n * Q.c : ℤ) : ℂ) = 0
    push_cast
    linear_combination (n : ℂ) * Q.point_quadratic hd + (n : ℂ) * (Q.point hd : ℂ) ^ 2 * ha
  exact congrArg UpperHalfPlane.coe (R.eq_point_of_quadratic hd z hp).symm

/-- Multiplication by two of the actual level-six CM point is still the
upper-half-plane point of a positive integral form with the same discriminant. -/
theorem LevelSixCMForm.exists_point_double {D : ℕ} (Q : LevelSixCMForm D) (hd : 0 < D) :
    ∃ R : PositiveCMForm D, (3 : ℤ) ∣ R.a ∧ R.b = Q.b ∧
      (R.point hd : ℂ) = 2 * (Q.point hd : ℂ) := by
  obtain ⟨k, hk⟩ := Q.level
  have hdiv : (2 : ℤ) ∣ Q.a := ⟨3 * k, by omega⟩
  refine ⟨Q.toPositiveCMForm.scalePeriods 2 (by norm_num) hdiv, ⟨k, ?_⟩, rfl, ?_⟩
  · change Q.a / 2 = 3 * k
    omega
  · simpa only [Int.cast_ofNat, LevelSixCMForm.point_toPositiveCMForm] using
      Q.toPositiveCMForm.point_scalePeriods hd 2 (by norm_num) hdiv

/-- A selected generator of the cyclic subgroup for the degeneracy
`τ ↦ nτ`, in the actual quotient group of the complex period lattice. -/
noncomputable def cmPeriodCyclicGenerator (z : ℍ) (n : ℕ) : ℂ ⧸ cmPeriodSpan z :=
  (cmPeriodSpan z).mkQ (1 / (n : ℂ))

private theorem cmPeriod_natCast_div_mem_iff (z : ℍ) (m n : ℕ) (hn : 0 < n) :
    (m : ℂ) / (n : ℂ) ∈ cmPeriodSpan z ↔ n ∣ m := by
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  constructor
  · intro h
    obtain ⟨a, b, hab⟩ := (mem_cmPeriodSpan z _).mp h
    have hi : a = 0 ∨ z.im = 0 := by
      simpa [Complex.add_im, Complex.mul_im, Complex.div_im] using congrArg Complex.im hab
    have ha : a = 0 := hi.resolve_right z.im_pos.ne'
    have hb : (b : ℂ) = (m : ℂ) / (n : ℂ) := by simpa [ha] using hab
    have hb' : b * (n : ℤ) = (m : ℤ) := by exact_mod_cast (eq_div_iff hnC).mp hb
    exact Int.natCast_dvd_natCast.mp ⟨b, by rw [mul_comm, hb']⟩
  · rintro ⟨k, rfl⟩
    apply (mem_cmPeriodSpan z _).mpr
    refine ⟨0, k, ?_⟩
    simp only [Int.cast_zero, zero_mul, zero_add, Int.cast_natCast, Nat.cast_mul]
    exact (eq_div_iff hnC).mpr (mul_comm _ _)

/-- The chosen quotient element has exactly the claimed additive order. -/
theorem addOrderOf_cmPeriodCyclicGenerator (z : ℍ) {n : ℕ} (hn : 0 < n) :
    addOrderOf (cmPeriodCyclicGenerator z n) = n := by
  have h (m : ℕ) : m • cmPeriodCyclicGenerator z n = 0 ↔ n ∣ m := by
    rw [cmPeriodCyclicGenerator, ← map_nsmul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    rw [nsmul_eq_mul, mul_one_div, cmPeriod_natCast_div_mem_iff z m n hn]
  refine (addOrderOf_eq_iff hn).mpr ⟨(h n).mpr dvd_rfl, ?_⟩
  intro m hlt hm hzero
  exact hlt.not_ge (Nat.le_of_dvd hm ((h m).mp hzero))

/-- The selected cyclic subgroup, generated by `1/n` modulo the period lattice. -/
noncomputable def cmPeriodCyclicSubgroup (z : ℍ) (n : ℕ) : AddSubgroup (ℂ ⧸ cmPeriodSpan z) :=
  AddSubgroup.zmultiples (cmPeriodCyclicGenerator z n)

/-- The inverse image of the selected subgroup is precisely `ℤτ + ℤ/n`. -/
theorem mem_cmPeriodCyclicSubgroup_iff (z : ℍ) {n : ℕ} (hn : 0 < n) (x : ℂ) :
    (cmPeriodSpan z).mkQ x ∈ cmPeriodCyclicSubgroup z n ↔
      x ∈ Submodule.span ℤ {(z : ℂ), 1 / (n : ℂ)} := by
  let L := cmPeriodSpan z
  let v : ℂ := 1 / (n : ℂ)
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hv : (n : ℂ) * v = 1 := mul_one_div_cancel hnC
  change L.mkQ x ∈ AddSubgroup.zmultiples (L.mkQ v) ↔
    x ∈ Submodule.span ℤ {(z : ℂ), v}
  rw [AddSubgroup.mem_zmultiples_iff, Submodule.mem_span_pair]
  constructor
  · rintro ⟨k, hk⟩
    have hsub : L.mkQ (x - k • v) = 0 := by rw [map_sub, map_zsmul, hk, sub_self]
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hsub
    obtain ⟨a, b, hab⟩ := (mem_cmPeriodSpan z _).mp hsub
    refine ⟨a, b * (n : ℤ) + k, ?_⟩
    simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_add, Int.cast_natCast] at hab ⊢
    linear_combination hab + (b : ℂ) * hv
  · rintro ⟨a, b, rfl⟩
    have hz : L.mkQ (z : ℂ) = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact Submodule.subset_span (by simp)
    exact ⟨b, by rw [map_add, map_zsmul, hz, zsmul_zero, zero_add, map_zsmul]⟩

/-- The order generator sends `1/n` modulo the actual period lattice to
`m/n`, where `m = (b+1)/2` and `n` divides the leading coefficient. -/
theorem PositiveCMForm.embeddedOmega_on_kernelGenerator {D : ℕ} (Q : PositiveCMForm D)
    (hd : 0 < D) (hD : D % 24 = 23) (n : ℕ) (hn : 0 < n) (hdiv : (n : ℤ) ∣ Q.a) :
    (cmPeriodSpan (Q.point hd)).mkQ
      (cmComplexEmbedding D QuadraticAlgebra.omega * (1 / (n : ℂ))) =
      Q.orderConstant • cmPeriodCyclicGenerator (Q.point hd) n := by
  let z := Q.point hd
  let L := cmPeriodSpan z
  change L.mkQ _ = Q.orderConstant • L.mkQ (1 / (n : ℂ))
  rw [← map_zsmul, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  obtain ⟨k, hk⟩ := hdiv
  have hkC : (Q.a : ℂ) = (n : ℂ) * (k : ℂ) := by exact_mod_cast hk
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  apply (mem_cmPeriodSpan z _).mpr
  refine ⟨k, 0, ?_⟩
  simp only [Q.embeddedOmega hd hD, hkC, zsmul_eq_mul, Int.cast_zero, add_zero]
  field_simp [hnC]
  ring

/-- In particular, the actual order-six generator is an eigenvector with
the scalar specified by the oriented form. -/
theorem LevelSixCMForm.embeddedOmega_on_orderSix {D : ℕ} (Q : LevelSixCMForm D)
    (hd : 0 < D) (hD : D % 24 = 23) :
    (cmPeriodSpan (Q.point hd)).mkQ
      (cmComplexEmbedding D QuadraticAlgebra.omega * (1 / 6 : ℂ)) =
      Q.toPositiveCMForm.orderConstant • cmPeriodCyclicGenerator (Q.point hd) 6 := by
  rw [LevelSixCMForm.point_toPositiveCMForm]
  exact Q.toPositiveCMForm.embeddedOmega_on_kernelGenerator hd hD 6 (by decide) Q.level

end NewmanParity
