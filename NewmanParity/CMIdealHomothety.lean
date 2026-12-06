module

public import NewmanParity.SingularModuli

/-!
# Embedded ideal homothety

Two nonzero fractional ideals give the same ideal class precisely when their
complex lattice images differ by a nonzero scalar. A complex homothety of the
embedded ideals comes from a field element: evaluate the scalar on any
nonzero ideal element and divide in the field.
-/

public section

open NumberField
open scoped nonZeroDivisors

namespace NewmanParity

/-- The lattice image of a nonzero fractional ideal under the fixed embedding. -/
@[expose] def cmLatticeImage (D : ℕ) (I : CMFractionalIdeal D) : Set ℂ :=
  {z | ∃ x ∈ (I : Set (CMField D)), cmComplexEmbedding D x = z}

private theorem cmClass_mk_eq_iff (D : ℕ) (I J : CMFractionalIdeal D) :
    ClassGroup.mk (CMField D) I = ClassGroup.mk (CMField D) J ↔
      ∃ u : (CMField D)ˣ, toPrincipalIdeal (𝓞 (CMField D)) (CMField D) u * I = J := by
  have hid (A : CMFractionalIdeal D) : Units.mapEquiv (MulEquiv.refl _) A = A := by
    apply Units.ext
    rfl
  constructor
  · intro h
    have he := congrArg (ClassGroup.equiv (CMField D)) h
    simp only [ClassGroup.equiv_mk, FractionalIdeal.canonicalEquiv_self,
      RingEquiv.coe_mulEquiv_refl, hid] at he
    obtain ⟨B, ⟨u, rfl⟩, hu⟩ := (QuotientGroup.mk'_eq_mk' _).mp he
    exact ⟨u, by simpa only [mul_comm] using hu⟩
  · rintro ⟨u, rfl⟩
    have h : ClassGroup.mk (CMField D) (toPrincipalIdeal (𝓞 (CMField D)) (CMField D) u) = 1 := by
      apply ClassGroup.mk_eq_one_iff.mpr
      rw [coe_toPrincipalIdeal, FractionalIdeal.coeToSubmodule_spanSingleton]
      exact ⟨u, rfl⟩
    rw [map_mul, h, one_mul]

/-- Ideal-class equality is equivalent to homothety of the actual complex
ideal lattices. -/
theorem cmClass_mk_eq_iff_latticeHomothety (D : ℕ) (I J : CMFractionalIdeal D) :
    ClassGroup.mk (CMField D) I = ClassGroup.mk (CMField D) J ↔
      ∃ u : ℂˣ, ∀ z : ℂ, z ∈ cmLatticeImage D J ↔
        ∃ x ∈ cmLatticeImage D I, (u : ℂ) * x = z := by
  let f := cmComplexEmbedding D
  rw [cmClass_mk_eq_iff]
  constructor
  · rintro ⟨v, rfl⟩
    let u : ℂˣ := Units.map f.toMonoidHom v
    have hu : (u : ℂ) = f (v : CMField D) := rfl
    refine ⟨u, ?_⟩
    intro z
    change (∃ y ∈ ((toPrincipalIdeal (𝓞 (CMField D)) (CMField D) v * I :
      CMFractionalIdeal D) : FractionalIdeal (𝓞 (CMField D))⁰ (CMField D)), f y = z) ↔
      ∃ x ∈ cmLatticeImage D I, (u : ℂ) * x = z
    simp only [Units.val_mul, coe_toPrincipalIdeal, FractionalIdeal.mem_singleton_mul]
    constructor
    · rintro ⟨y, ⟨x, hx, rfl⟩, hy⟩
      exact ⟨f x, ⟨x, hx, rfl⟩, by simpa only [hu, ← map_mul] using hy⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, h⟩
      exact ⟨(v : CMField D) * x, ⟨x, hx, rfl⟩, by simpa only [hu, map_mul] using h⟩
  · rintro ⟨u, h⟩
    obtain ⟨a, ha, haI⟩ := FractionalIdeal.exists_ne_zero_mem_isInteger (Units.ne_zero I)
    let x := algebraMap (𝓞 (CMField D)) (CMField D) a
    have hx : x ≠ 0 := (IsFractionRing.injective _ _).ne ha
    obtain ⟨y, _, hy⟩ := (h (u * f x)).mpr ⟨f x, ⟨x, haI, rfl⟩, rfl⟩
    have hfx : f x ≠ 0 := (map_ne_zero_iff f f.injective).mpr hx
    have hy0 : y ≠ 0 := (map_ne_zero_iff f f.injective).mp
      (hy.trans_ne (mul_ne_zero u.ne_zero hfx))
    let v := Units.mk0 (y / x) (div_ne_zero hy0 hx)
    have hv : f (v : CMField D) = (u : ℂ) := by
      change f (y / x) = _
      change f y = (u : ℂ) * f x at hy
      rw [map_div₀ f, hy, mul_div_cancel_right₀ _ hfx]
    refine ⟨v, ?_⟩
    apply Units.ext
    ext b
    rw [Units.val_mul, coe_toPrincipalIdeal, FractionalIdeal.mem_singleton_mul]
    constructor
    · rintro ⟨c, hc, rfl⟩
      have he := (h (f ((v : CMField D) * c))).mpr
        ⟨f c, ⟨c, hc, rfl⟩, by rw [map_mul f, hv]⟩
      obtain ⟨d, hd, hd'⟩ := he
      exact f.injective hd' ▸ hd
    · intro hb
      obtain ⟨_, ⟨c, hc, rfl⟩, hc'⟩ := (h (f b)).mp ⟨b, hb, rfl⟩
      refine ⟨c, hc, f.injective ?_⟩
      change f b = f ((v : CMField D) * c)
      rw [map_mul f, hv]
      exact hc'.symm

end NewmanParity
