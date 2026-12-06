module

public import NewmanParity.CMStableLattices
public import NewmanParity.PositiveCMForms
import Mathlib.Tactic.FieldSimp

/-!
# Quadratic forms and ideal lattices

An integral form of fundamental negative discriminant yields a normalized
fractional ideal lattice. The coordinates of multiplication by the embedded
maximal-order generator record the middle coefficient of the form.
-/

public section

namespace NewmanParity

/-- In the split progression `b` is odd, and `m` is its corresponding
coefficient in the action of the maximal-order generator. -/
def PositiveCMForm.orderConstant {D : ℕ} (Q : PositiveCMForm D) : ℤ := (Q.b + 1) / 2

theorem PositiveCMForm.two_mul_orderConstant {D : ℕ} (Q : PositiveCMForm D)
    (hD : D % 24 = 23) : 2 * Q.orderConstant = Q.b + 1 := by
  have hd : (D : ℤ) % 4 = 3 := by omega
  have hb : Q.b % 2 = 1 := by
    by_contra h
    have he : Q.b % 2 = 0 := by omega
    have hh : Q.b = 2 * (Q.b / 2) := by omega
    have hprod : Q.b ^ 2 - 4 * Q.a * Q.c =
        4 * ((Q.b / 2) ^ 2 - Q.a * Q.c) := by
      nth_rw 1 [hh]
      ring
    have := Q.disc
    rw [hprod] at this
    omega
  unfold orderConstant
  omega

/-- The embedded generator has coordinates `(a,m)` on the normalized basis
`(τ,1)` of the form. -/
theorem PositiveCMForm.embeddedOmega {D : ℕ} (Q : PositiveCMForm D) (hd : 0 < D)
    (hD : D % 24 = 23) :
    cmComplexEmbedding D QuadraticAlgebra.omega =
      (Q.a : ℂ) * (Q.point hd : ℂ) + (Q.orderConstant : ℂ) := by
  have ha : (Q.a : ℝ) ≠ 0 := by exact_mod_cast Q.a_pos.ne'
  have hm : 2 * (Q.orderConstant : ℂ) = (Q.b : ℂ) + 1 := by
    exact_mod_cast Q.two_mul_orderConstant hD
  have hp : 2 * (Q.a : ℂ) * (Q.point hd : ℂ) + Q.b =
      (Real.sqrt D : ℂ) * Complex.I := by
    apply Complex.ext
    · simp [Complex.add_re, Complex.mul_re, Q.point_re hd]
      field_simp [ha]
      simp
    · simp [Complex.add_im, Complex.mul_im, Q.point_im hd]
      field_simp [ha]
  rw [cmComplexEmbedding_omega D hD]
  linear_combination (-1 / 2 : ℂ) * (hp + hm)

/-- The product of the embedded generator and `τ` has integral coordinates
`(m-b,-c)` on the normalized basis. -/
theorem PositiveCMForm.embeddedOmega_mul_point {D : ℕ} (Q : PositiveCMForm D) (hd : 0 < D)
    (hD : D % 24 = 23) :
    cmComplexEmbedding D QuadraticAlgebra.omega * (Q.point hd : ℂ) =
      ((Q.orderConstant : ℂ) - Q.b) * (Q.point hd : ℂ) - Q.c := by
  rw [Q.embeddedOmega hd hD]
  linear_combination Q.point_quadratic hd

/-- The normalized form lattice `ℤτ + ℤ` is stable under the embedded
generator of the quadratic order. -/
theorem PositiveCMForm.span_stable {D : ℕ} (Q : PositiveCMForm D) (hd : 0 < D)
    (hD : D % 24 = 23) {z : ℂ}
    (hz : z ∈ Submodule.span ℤ {(Q.point hd : ℂ), 1}) :
    cmComplexEmbedding D QuadraticAlgebra.omega * z ∈
      Submodule.span ℤ {(Q.point hd : ℂ), 1} := by
  let τ : ℂ := Q.point hd
  let ω := cmComplexEmbedding D QuadraticAlgebra.omega
  obtain ⟨r, s, rfl⟩ := Submodule.mem_span_pair.mp hz
  refine Submodule.mem_span_pair.mpr ⟨r * (Q.orderConstant - Q.b) + s * Q.a,
    -(r * Q.c) + s * Q.orderConstant, ?_⟩
  change _ = ω * (r • τ + s • (1 : ℂ))
  simp only [zsmul_eq_mul, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_neg, mul_one]
  have hτ : ω * τ = ((Q.orderConstant : ℂ) - Q.b) * τ - Q.c :=
    Q.embeddedOmega_mul_point hd hD
  have h1 : ω = (Q.a : ℂ) * τ + (Q.orderConstant : ℂ) := Q.embeddedOmega hd hD
  linear_combination -(r : ℂ) * hτ - (s : ℂ) * h1

/-- For a fundamental discriminant the normalized form lattice is the actual
embedded image of a nonzero fractional ideal of the maximal order. -/
theorem PositiveCMForm.exists_normalizedFractionalIdeal {D : ℕ} (Q : PositiveCMForm D)
    (hd : 0 < D) (hD : D % 24 = 23) (hsq : Squarefree D) :
    ∃ I : CMFractionalIdeal D, ∀ z : ℂ,
      z ∈ Submodule.span ℤ {(Q.point hd : ℂ), 1} ↔
        ∃ x ∈ (I : Set (CMField D)), cmComplexEmbedding D x = z := by
  obtain ⟨I, hI⟩ := exists_cmFractionalIdeal_of_stable D hD hsq (Q.point hd) 1 one_ne_zero
    (fun _ hz ↦ Q.span_stable hd hD hz)
  exact ⟨I, fun z ↦ by simpa only [one_mul] using hI z⟩

end NewmanParity
