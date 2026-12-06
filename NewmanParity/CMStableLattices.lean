module

public import NewmanParity.SingularModuli

/-!
# From a CM-stable complex lattice to a fractional ideal

A lattice stable under multiplication by the embedded generator of the full CM order
is homothetic to the image of an actual nonzero fractional ideal. Dividing by a
nonzero period puts both generators in the embedded quadratic field.
-/

public section

open scoped nonZeroDivisors

namespace NewmanParity

open NumberField

private theorem cmOmega_ne_int (D : ℕ) (m : ℤ) :
    cmComplexEmbedding D QuadraticAlgebra.omega ≠ (m : ℂ) := by
  intro h
  rw [← map_intCast (cmComplexEmbedding D)] at h
  have he := (cmComplexEmbedding D).injective h
  have him := congrArg QuadraticAlgebra.im he
  simp at him

private theorem cmOrder_coe_coords (D : ℕ) (hD : D % 24 = 23) (hsq : Squarefree D)
    (a : 𝓞 (CMField D)) :
    ∃ m n : ℤ, (a : CMField D) = (m : CMField D) + (n : CMField D) * QuadraticAlgebra.omega := by
  let e := cmOrderEquivRingOfIntegers D hD hsq
  let v := e.symm a
  refine ⟨v.re, v.im, ?_⟩
  calc
    (a : CMField D) = (e v : CMField D) := by rw [RingEquiv.apply_symm_apply]
    _ = _ := by
      rw [cmOrderEquivRingOfIntegers_coe]
      ext <;> simp

/-- A two-generator complex lattice stable under the full maximal order generator is
homothetic to the embedded image of an ideal representing a CM ideal class. -/
theorem exists_cmFractionalIdeal_of_stable (D : ℕ) (hD : D % 24 = 23) (hsq : Squarefree D)
    (w₁ w₂ : ℂ) (hw₂ : w₂ ≠ 0)
    (hstable : ∀ z ∈ Submodule.span ℤ {w₁, w₂},
      cmComplexEmbedding D QuadraticAlgebra.omega * z ∈ Submodule.span ℤ {w₁, w₂}) :
    ∃ I : CMFractionalIdeal D, ∀ z : ℂ,
      z ∈ Submodule.span ℤ {w₁, w₂} ↔
        ∃ x ∈ (I : Set (CMField D)), w₂ * cmComplexEmbedding D x = z := by
  let S : Submodule ℤ ℂ := Submodule.span ℤ {w₁, w₂}
  let f := cmComplexEmbedding D
  let ω : CMField D := QuadraticAlgebra.omega
  let φ : CMField D →+ ℂ :=
    { toFun := fun x ↦ w₂ * f x
      map_zero' := by simp
      map_add' := by intro x y; simp [mul_add] }
  have hφ : Function.Injective φ :=
    fun _ _ h ↦ f.injective (mul_left_cancel₀ hw₂ h)
  have hw₁S : w₁ ∈ S := Submodule.subset_span (by simp)
  have hw₂S : w₂ ∈ S := Submodule.subset_span (by simp)
  have hgen (z : ℂ) : z ∈ S ↔ ∃ m n : ℤ, m • w₁ + n • w₂ = z :=
    Submodule.mem_span_pair
  obtain ⟨m, n, hmn⟩ := (hgen _).mp (hstable w₂ hw₂S)
  have hm : m ≠ 0 := by
    intro hm0
    apply cmOmega_ne_int D n
    apply mul_right_cancel₀ hw₂
    simpa [hm0, zsmul_eq_mul] using hmn.symm
  let y : CMField D := (ω - (n : CMField D)) / (m : CMField D)
  have hy : φ y = w₁ := by
    change w₂ * f ((ω - (n : CMField D)) / (m : CMField D)) = w₁
    rw [map_div₀ f, map_sub f, map_intCast, map_intCast, ← mul_div_assoc]
    apply (div_eq_iff (by exact_mod_cast hm)).mpr
    simp only [zsmul_eq_mul] at hmn
    change w₂ * (f ω - (n : ℂ)) = w₁ * (m : ℂ)
    change (m : ℂ) * w₁ + (n : ℂ) * w₂ = f ω * w₂ at hmn
    linear_combination -hmn
  have hφone : φ 1 = w₂ := by change w₂ * f 1 = w₂; simp
  let J : Submodule (𝓞 (CMField D)) (CMField D) :=
    { carrier := {x | φ x ∈ S}
      zero_mem' := by simp
      add_mem' := by
        intro a b ha hb
        change φ (a + b) ∈ S
        rw [map_add]
        exact add_mem ha hb
      smul_mem' := by
        intro a x hx
        obtain ⟨r, s, hrs⟩ := cmOrder_coe_coords D hD hsq a
        have hcalc : φ (a • x) = r • φ x + s • (f ω * φ x) := by
          change w₂ * f ((a : CMField D) * x) = r • (w₂ * f x) + s • (f ω * (w₂ * f x))
          rw [hrs, map_mul, map_add, map_mul, map_intCast, map_intCast, zsmul_eq_mul, zsmul_eq_mul]
          ring
        change φ (a • x) ∈ S
        rw [hcalc]
        exact add_mem (zsmul_mem hx _) (zsmul_mem (hstable _ hx) _) }
  have hyJ : y ∈ J := by change φ y ∈ S; rwa [hy]
  have h1J : (1 : CMField D) ∈ J := by change φ 1 ∈ S; rwa [hφone]
  have hFG : J.FG := by
    classical
    refine ⟨{y, 1}, ?_⟩
    simp only [Finset.coe_insert, Finset.coe_singleton]
    apply le_antisymm
    · rw [Submodule.span_le]
      intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | hx
      · exact hyJ
      · rwa [Set.mem_singleton_iff.mp hx]
    · intro x hx
      obtain ⟨r, s, hrs⟩ := (hgen (φ x)).mp (show φ x ∈ S from hx)
      have he : r • y + s • 1 = x := by
        apply hφ
        simpa only [map_add, map_zsmul, hy, hφone] using hrs
      rw [← he]
      exact add_mem (zsmul_mem (Submodule.subset_span (by simp)) _)
        (zsmul_mem (Submodule.subset_span (by simp)) _)
  let J' : FractionalIdeal (𝓞 (CMField D))⁰ (CMField D) :=
    ⟨J, FractionalIdeal.isFractional_of_fg hFG⟩
  have hJ' : J' ≠ 0 := by
    intro hj
    have h : (1 : CMField D) ∈ J' := h1J
    rw [hj, FractionalIdeal.mem_zero_iff] at h
    exact one_ne_zero h
  let I : CMFractionalIdeal D := Units.mk0 J' hJ'
  refine ⟨I, fun z ↦ ⟨?_, ?_⟩⟩
  · intro hz
    obtain ⟨r, s, hrs⟩ := (hgen z).mp hz
    have h : r • y + s • (1 : CMField D) ∈ J := add_mem (zsmul_mem hyJ _) (zsmul_mem h1J _)
    refine ⟨r • y + s • (1 : CMField D), h, ?_⟩
    change φ (r • y + s • 1) = z
    simpa only [map_add, map_zsmul, hy, hφone] using hrs
  · rintro ⟨x, hx, rfl⟩
    exact hx

end NewmanParity
