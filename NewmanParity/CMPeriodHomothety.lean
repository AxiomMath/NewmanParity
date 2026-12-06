module

public import NewmanParity.CMFormLatticeConverse
import Mathlib.Tactic.FieldSimp

/-!
# Homothety and a change of positive periods

The normalized period lattices of two points in the upper half-plane are
homothetic exactly when their ratio is transformed by an integral
determinant-one matrix.
-/

public section

open UpperHalfPlane
open scoped MatrixGroups

namespace NewmanParity

/-- The normalized period lattice `ℤτ + ℤ` of a point in the upper half-plane. -/
@[expose] def cmPeriodSpan (τ : ℍ) : Submodule ℤ ℂ := Submodule.span ℤ {(τ : ℂ), 1}

theorem mem_cmPeriodSpan (τ : ℍ) (x : ℂ) :
    x ∈ cmPeriodSpan τ ↔ ∃ a b : ℤ, (a : ℂ) * (τ : ℂ) + (b : ℂ) = x := by
  simp only [cmPeriodSpan, Submodule.mem_span_pair, zsmul_eq_mul, mul_one]

/-- The denominator and numerator give the two scaled periods of a modular
transformation of a point. -/
theorem cmPeriod_mobius_periods (g : SL(2, ℤ)) (z : ℍ) :
    let u : ℂ := (g 1 0 : ℤ) * (z : ℂ) + (g 1 1 : ℤ)
    u ≠ 0 ∧ u * ((g • z : ℍ) : ℂ) = (g 0 0 : ℤ) * (z : ℂ) + (g 0 1 : ℤ) := by
  let u : ℂ := (g 1 0 : ℤ) * (z : ℂ) + (g 1 1 : ℤ)
  have hu : u ≠ 0 := denom_ne_zero (g : GL (Fin 2) ℝ) z
  refine ⟨hu, ?_⟩
  rw [mul_comm u, ← eq_div_iff hu]
  simpa using coe_specialLinearGroup_apply g z

/-- A modular change of periods induces homothety by its denominator. -/
theorem cmPeriodSpan_mobius (g : SL(2, ℤ)) (z : ℍ) :
    let u : ℂ := (g 1 0 : ℤ) * (z : ℂ) + (g 1 1 : ℤ)
    ∀ x : ℂ, x ∈ cmPeriodSpan z ↔ ∃ y ∈ cmPeriodSpan (g • z), u * y = x := by
  let a : ℤ := g 0 0
  let b : ℤ := g 0 1
  let c : ℤ := g 1 0
  let d : ℤ := g 1 1
  let w : ℍ := g • z
  let u : ℂ := (c : ℂ) * (z : ℂ) + (d : ℂ)
  have hdet : a * d - b * c = 1 := by
    simpa only [Matrix.det_fin_two] using g.det_coe
  have hdet' : (a : ℂ) * d - (b : ℂ) * c = 1 := by exact_mod_cast hdet
  have hu : u * (w : ℂ) = (a : ℂ) * (z : ℂ) + (b : ℂ) :=
    (cmPeriod_mobius_periods g z).2
  have hcalc (m n : ℤ) :
      u * ((m : ℂ) * (w : ℂ) + (n : ℂ)) =
        ((m * a + n * c : ℤ) : ℂ) * (z : ℂ) + ((m * b + n * d : ℤ) : ℂ) := by
    rw [mul_add, mul_left_comm u, hu]
    push_cast
    change _ + ((c : ℂ) * (z : ℂ) + (d : ℂ)) * (n : ℂ) = _
    ring
  change ∀ x, x ∈ cmPeriodSpan z ↔ ∃ y ∈ cmPeriodSpan w, u * y = x
  intro x
  constructor
  · intro hx
    obtain ⟨m, n, rfl⟩ := (mem_cmPeriodSpan z x).mp hx
    let r := d * m - c * n
    let s := a * n - b * m
    refine ⟨(r : ℂ) * (w : ℂ) + (s : ℂ), (mem_cmPeriodSpan _ _).mpr ⟨r, s, rfl⟩, ?_⟩
    rw [hcalc]
    unfold r s
    push_cast
    linear_combination ((m : ℂ) * (z : ℂ) + (n : ℂ)) * hdet'
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨r, s, rfl⟩ := (mem_cmPeriodSpan w y).mp hy
    exact (mem_cmPeriodSpan z _).mpr ⟨r * a + s * c, r * b + s * d, (hcalc r s).symm⟩

/-- The oriented change of basis of homothetic normalized period lattices
has determinant one. -/
theorem exists_sl_smul_of_cmPeriodSpan_homothety (z w : ℍ) (u : ℂˣ)
    (h : ∀ x : ℂ, x ∈ cmPeriodSpan z ↔ ∃ y ∈ cmPeriodSpan w, (u : ℂ) * y = x) :
    ∃ g : SL(2, ℤ), g • z = w := by
  have hz : (z : ℂ) ∈ cmPeriodSpan z := Submodule.subset_span (by simp)
  have hz1 : (1 : ℂ) ∈ cmPeriodSpan z := Submodule.subset_span (by simp)
  have hw : (w : ℂ) ∈ cmPeriodSpan w := Submodule.subset_span (by simp)
  have hw1 : (1 : ℂ) ∈ cmPeriodSpan w := Submodule.subset_span (by simp)
  obtain ⟨a, b, hab⟩ := (mem_cmPeriodSpan z _).mp ((h _).mpr ⟨w, hw, rfl⟩)
  obtain ⟨c, d, hcd⟩ := (mem_cmPeriodSpan z _).mp ((h _).mpr ⟨1, hw1, rfl⟩)
  rw [mul_one] at hcd
  obtain ⟨x, hx, hxz⟩ := (h _).mp hz
  obtain ⟨y, hy, hy1⟩ := (h _).mp hz1
  obtain ⟨A, B, rfl⟩ := (mem_cmPeriodSpan w x).mp hx
  obtain ⟨C, E, rfl⟩ := (mem_cmPeriodSpan w y).mp hy
  have hcoords (m n : ℤ) :
      (u : ℂ) * ((m : ℂ) * (w : ℂ) + (n : ℂ)) =
        ((m * a + n * c : ℤ) : ℂ) * (z : ℂ) + ((m * b + n * d : ℤ) : ℂ) := by
    rw [mul_add, mul_left_comm (u : ℂ), ← hab, ← hcd]
    push_cast
    ring
  rw [hcoords] at hxz hy1
  have hz_eq : (z : ℂ) = ((1 : ℤ) : ℂ) * z + ((0 : ℤ) : ℂ) := by norm_num
  have h1_eq : (1 : ℂ) = ((0 : ℤ) : ℂ) * z + ((1 : ℤ) : ℂ) := by norm_num
  have hxz' := cmPeriod_int_coordinates_inj z (hxz.trans hz_eq)
  have hy1' := cmPeriod_int_coordinates_inj z (hy1.trans h1_eq)
  have hdet_prod : (a * d - b * c) * (A * E - B * C) = 1 := by
    calc
      _ = (A * a + B * c) * (C * b + E * d) - (A * b + B * d) * (C * a + E * c) := by ring
      _ = 1 := by simp [hxz'.1, hxz'.2, hy1'.1, hy1'.2]
  have hwdiv : (w : ℂ) = ((a : ℂ) * (z : ℂ) + (b : ℂ)) / ((c : ℂ) * (z : ℂ) + (d : ℂ)) := by
    rw [hcd]
    exact (eq_div_iff u.ne_zero).mpr ((mul_comm _ _).trans hab.symm)
  have hnorm : 0 < Complex.normSq ((c : ℂ) * (z : ℂ) + (d : ℂ)) := by
    rw [hcd]
    exact Complex.normSq_pos.mpr u.ne_zero
  have him := congrArg Complex.im hwdiv
  rw [Complex.div_im, ← sub_div] at him
  have hreal := (eq_div_iff hnorm.ne').mp him
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.intCast_re, Complex.intCast_im, zero_mul, add_zero, sub_zero] at hreal
  have hpos : 0 < ((a * d - b * c : ℤ) : ℝ) * (z : ℂ).im := by
    have h := mul_pos w.im_pos hnorm
    change 0 < (w : ℂ).im * _ at h
    rw [hreal] at h
    convert h using 1
    push_cast
    ring
  have hdet : a * d - b * c = 1 := by
    have hp : 0 < a * d - b * c := by exact_mod_cast pos_of_mul_pos_left hpos z.im_pos.le
    have hUnit : IsUnit (a * d - b * c) :=
      ⟨⟨_, _, hdet_prod, by rwa [mul_comm]⟩, rfl⟩
    rcases Int.isUnit_iff.mp hUnit with h' | h'
    · exact h'
    · omega
  let g : SL(2, ℤ) := ⟨!![a, b; c, d], by simpa [Matrix.det_fin_two] using hdet⟩
  refine ⟨g, UpperHalfPlane.ext ?_⟩
  rw [coe_specialLinearGroup_apply, hwdiv]
  rfl

end NewmanParity
