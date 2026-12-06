module

public import NewmanParity.CMArithmetic
public import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
public import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
public import Mathlib.NumberTheory.NumberField.FractionalIdeal

/-!
# Singular moduli of imaginary quadratic ideal lattices

We fix the complex embedding for which `(1 + √(-D))/2` has positive imaginary part.
The complex class polynomial is the product of the linear factors of the usual
Weierstrass lattice `j`-invariants. These invariants are independent of the ideal
representative because their defining Eisenstein sums have weights `4` and `6`.
-/

public section

open scoped nonZeroDivisors BigOperators

namespace NewmanParity

open NumberField

/-- A representative complex embedding of the CM field. -/
noncomputable def cmComplexEmbedding (D : ℕ) : CMField D →ₐ[ℚ] ℂ := by
  let d := Real.sqrt (4 * (cmShift D : ℝ) - 1)
  have hd : (d : ℂ) ^ 2 = 4 * (cmShift D : ℂ) - 1 := by
    have hc : (1 : ℝ) ≤ (cmShift D : ℝ) := by
      exact_mod_cast (show 1 ≤ cmShift D by unfold cmShift; omega)
    have h := Real.sq_sqrt (show 0 ≤ 4 * (cmShift D : ℝ) - 1 by linarith)
    exact_mod_cast (show d ^ 2 = 4 * (cmShift D : ℝ) - 1 from h)
  let ω : ℂ := (1 + (d : ℂ) * Complex.I) / 2
  refine QuadraticAlgebra.lift ?_
  refine ⟨ω, ?_⟩
  have hI := Complex.I_sq
  simp only [Algebra.smul_def, map_neg, map_natCast, map_one, one_mul, mul_one]
  dsimp [ω]
  calc
    _ = (1 + 2 * (d : ℂ) * Complex.I + (d : ℂ) ^ 2 * Complex.I ^ 2) / 4 := by ring
    _ = _ := by rw [hd, hI]; ring

/-- In the split progression the embedded maximal-order generator is
`(1 + √D i) / 2`, with the positive square root. -/
theorem cmComplexEmbedding_omega (D : ℕ) (hD : D % 24 = 23) :
    cmComplexEmbedding D QuadraticAlgebra.omega = (1 + (Real.sqrt D : ℂ) * Complex.I) / 2 := by
  unfold cmComplexEmbedding
  dsimp only
  rw [QuadraticAlgebra.lift_apply_apply]
  have h : 4 * (cmShift D : ℝ) = (D : ℝ) + 1 := by
    exact_mod_cast (show 4 * cmShift D = D + 1 by unfold cmShift; omega)
  simp [h]

/-- Nonzero fractional ideals of the maximal order. -/
abbrev CMFractionalIdeal (D : ℕ) := (FractionalIdeal (𝓞 (CMField D))⁰ (CMField D))ˣ

/-- The Eisenstein lattice sum `Σ_{λ ≠ 0} λ⁻ᵏ`; the zero summand vanishes for `k > 0`. -/
noncomputable def cmLatticeG (D : ℕ) (I : CMFractionalIdeal D) (k : ℕ) : ℂ :=
  ∑' z : (I : FractionalIdeal (𝓞 (CMField D))⁰ (CMField D)),
    ((cmComplexEmbedding D (z : CMField D)) ^ k)⁻¹

/-- The lattice `j`-invariant in the normalization with leading Fourier term `q⁻¹`. -/
noncomputable def cmLatticeJ (D : ℕ) (I : CMFractionalIdeal D) : ℂ :=
  let g₂ := 60 * cmLatticeG D I 4
  let g₃ := 140 * cmLatticeG D I 6
  1728 * g₂ ^ 3 / (g₂ ^ 3 - 27 * g₃ ^ 2)

private noncomputable def cmPrincipalMulEquiv (D : ℕ) (I : CMFractionalIdeal D)
    (u : (CMField D)ˣ) :
    (I : FractionalIdeal (𝓞 (CMField D))⁰ (CMField D)) ≃
      ((toPrincipalIdeal (𝓞 (CMField D)) (CMField D) u * I : CMFractionalIdeal D) :
        FractionalIdeal (𝓞 (CMField D))⁰ (CMField D)) := by
  refine Equiv.ofBijective (fun z ↦ ⟨(u : CMField D) * z, ?_⟩) ⟨?_, ?_⟩
  · change _ ∈ (↑(toPrincipalIdeal (𝓞 (CMField D)) (CMField D) u * I) :
      FractionalIdeal (𝓞 (CMField D))⁰ (CMField D))
    rw [Units.val_mul, coe_toPrincipalIdeal, FractionalIdeal.mem_singleton_mul]
    exact ⟨z, z.2, rfl⟩
  · intro x y h
    exact Subtype.ext (mul_left_cancel₀ u.ne_zero (congrArg Subtype.val h))
  · intro z
    have h : (z : CMField D) ∈ (↑(toPrincipalIdeal (𝓞 (CMField D)) (CMField D) u * I) :
        FractionalIdeal (𝓞 (CMField D))⁰ (CMField D)) := z.2
    simp only [Units.val_mul, coe_toPrincipalIdeal, FractionalIdeal.mem_singleton_mul] at h
    obtain ⟨y, hy, heq⟩ := h
    exact ⟨⟨y, hy⟩, Subtype.ext heq.symm⟩

private theorem cmLatticeG_principal_mul (D : ℕ) (I : CMFractionalIdeal D) (u : (CMField D)ˣ)
    (k : ℕ) :
    cmLatticeG D (toPrincipalIdeal (𝓞 (CMField D)) (CMField D) u * I) k =
      ((cmComplexEmbedding D u) ^ k)⁻¹ * cmLatticeG D I k := by
  let e := cmPrincipalMulEquiv D I u
  calc
    _ = ∑' z, ((cmComplexEmbedding D (e z : CMField D)) ^ k)⁻¹ :=
      (e.tsum_eq fun z ↦ ((cmComplexEmbedding D (z : CMField D)) ^ k)⁻¹).symm
    _ = _ := by
      rw [cmLatticeG, ← tsum_mul_left]
      apply tsum_congr
      intro z
      change ((cmComplexEmbedding D (u * (z : CMField D))) ^ k)⁻¹ = _
      rw [map_mul, mul_pow, mul_inv_rev, mul_comm]

/-- Homotheties of the ideal lattice do not change its `j`-invariant. -/
theorem cmLatticeJ_principal_mul (D : ℕ) (I : CMFractionalIdeal D) (u : (CMField D)ˣ) :
    cmLatticeJ D (toPrincipalIdeal (𝓞 (CMField D)) (CMField D) u * I) =
      cmLatticeJ D I := by
  have hu : cmComplexEmbedding D (u : CMField D) ≠ 0 :=
    fun h ↦ u.ne_zero ((cmComplexEmbedding D).injective (h.trans (map_zero _).symm))
  unfold cmLatticeJ
  rw [cmLatticeG_principal_mul, cmLatticeG_principal_mul]
  have hg₂ : (60 * (((cmComplexEmbedding D (u : CMField D)) ^ 4)⁻¹ * cmLatticeG D I 4)) ^ 3 =
      (((cmComplexEmbedding D (u : CMField D)) ^ 12)⁻¹) * (60 * cmLatticeG D I 4) ^ 3 := by
    simp only [mul_pow, ← inv_pow, ← pow_mul]
    ring
  have hg₃ : (140 * (((cmComplexEmbedding D (u : CMField D)) ^ 6)⁻¹ * cmLatticeG D I 6)) ^ 2 =
      (((cmComplexEmbedding D (u : CMField D)) ^ 12)⁻¹) * (140 * cmLatticeG D I 6) ^ 2 := by
    simp only [mul_pow, ← inv_pow, ← pow_mul]
    ring
  dsimp only
  rw [hg₂, hg₃, mul_left_comm (27 : ℂ), ← mul_sub, mul_left_comm (1728 : ℂ),
    mul_div_mul_left _ _ (inv_ne_zero (pow_ne_zero _ hu))]

private theorem cmClassMap_surjective (D : ℕ) :
    Function.Surjective (ClassGroup.mk (CMField D) :
      CMFractionalIdeal D → ClassGroup (𝓞 (CMField D))) := by
  intro A
  obtain ⟨I, hI⟩ := ClassGroup.mk0_surjective A
  exact ⟨FractionalIdeal.mk0 (CMField D) I, (ClassGroup.mk_mk0 _ I).trans hI⟩

private theorem cmLatticeJ_eq_of_mk_eq (D : ℕ) (I J : CMFractionalIdeal D)
    (h : ClassGroup.mk (CMField D) I = ClassGroup.mk (CMField D) J) :
    cmLatticeJ D I = cmLatticeJ D J := by
  have h' := congrArg (ClassGroup.equiv (CMField D)) h
  have hid (A : CMFractionalIdeal D) : Units.mapEquiv (MulEquiv.refl _) A = A := by
    apply Units.ext
    rfl
  simp only [ClassGroup.equiv_mk, FractionalIdeal.canonicalEquiv_self,
    RingEquiv.coe_mulEquiv_refl, hid] at h'
  obtain ⟨B, ⟨u, rfl⟩, rfl⟩ := (QuotientGroup.mk'_eq_mk' _).mp h'
  rw [mul_comm, cmLatticeJ_principal_mul]

/-- Singular modulus attached to the ideal class. -/
noncomputable def cmClassJ (D : ℕ) (A : ClassGroup (𝓞 (CMField D))) : ℂ :=
  cmLatticeJ D ((cmClassMap_surjective D A).choose)

theorem cmClassJ_mk (D : ℕ) (I : CMFractionalIdeal D) :
    cmClassJ D (ClassGroup.mk (CMField D) I) = cmLatticeJ D I := by
  unfold cmClassJ
  exact cmLatticeJ_eq_of_mk_eq D _ _ ((cmClassMap_surjective D _).choose_spec)

/-- The product defining the classical Hilbert class polynomial, with coefficients viewed in `ℂ`.
For squarefree `D ≡ 23 (mod 24)` this uses the maximal order of discriminant `-D`. -/
noncomputable def cmClassPolynomial (D : ℕ) : Polynomial ℂ :=
  ∏ A : ClassGroup (𝓞 (CMField D)), (Polynomial.X - Polynomial.C (cmClassJ D A))

theorem cmClassPolynomial_monic (D : ℕ) : (cmClassPolynomial D).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun A _ ↦ Polynomial.monic_X_sub_C (cmClassJ D A)

theorem cmClassPolynomial_natDegree (D : ℕ) :
    (cmClassPolynomial D).natDegree = cmClassNumber D := by
  unfold cmClassPolynomial
  rw [Polynomial.natDegree_prod _ _ fun A _ ↦ (Polynomial.monic_X_sub_C (cmClassJ D A)).ne_zero]
  simp [cmClassNumber, NumberField.classNumber]

private theorem cmComplexEmbedding_im (D : ℕ) (z : CMField D) :
    (cmComplexEmbedding D z).im = (z.im : ℝ) * (Real.sqrt (4 * (cmShift D : ℝ) - 1) / 2) := by
  change ((z.re : ℚ) • (1 : ℂ) + (z.im : ℚ) •
    ((1 + (Real.sqrt (4 * (cmShift D : ℝ) - 1) : ℂ) * Complex.I) / 2)).im = _
  norm_num [Rat.smul_def, div_eq_mul_inv, Complex.mul_im, Complex.add_im]

private theorem cmRatio_im_ne_zero (D : ℕ) (b : Module.Basis (Fin 2) ℚ (CMField D)) :
    ((cmComplexEmbedding D (b 1)) / (cmComplexEmbedding D (b 0))).im ≠ 0 := by
  intro h
  let z := b 1 / b 0
  have hz : (cmComplexEmbedding D z).im = 0 := by simpa [z] using h
  rw [cmComplexEmbedding_im] at hz
  have hc : (1 : ℝ) ≤ (cmShift D : ℝ) := by
    exact_mod_cast (show 1 ≤ cmShift D by unfold cmShift; omega)
  have hd := Real.sqrt_pos.2 (show 0 < 4 * (cmShift D : ℝ) - 1 by linarith)
  have him : z.im = 0 := by
    exact_mod_cast (mul_eq_zero.mp hz).resolve_right (by positivity)
  have hscalar : (algebraMap ℚ (CMField D) z.re) = z := by ext <;> simp [him]
  have hb0 : b 0 ≠ 0 := b.ne_zero 0
  have hvec : ![b 0, b 1] = (b : Fin 2 → CMField D) := by
    funext i
    fin_cases i <;> rfl
  have hpair : LinearIndependent ℚ ![b 0, b 1] := hvec ▸ b.linearIndependent
  apply (LinearIndependent.pair_iff' hb0).mp hpair z.re
  rw [Algebra.smul_def, hscalar, div_mul_cancel₀ _ hb0]

/-- A fractional ideal lattice admits an integral basis with positively oriented period ratio. -/
theorem exists_cmFractionalBasis (D : ℕ) (I : CMFractionalIdeal D) :
    ∃ b : Module.Basis (Fin 2) ℚ (CMField D),
      (∀ z : CMField D, z ∈ Submodule.span ℤ (Set.range b) ↔ z ∈ (I : Set (CMField D))) ∧
      0 < ((cmComplexEmbedding D (b 1)) / (cmComplexEmbedding D (b 0))).im := by
  let b₀ := basisOfFractionalIdeal (CMField D) I
  let b := b₀.reindex (b₀.indexEquiv (QuadraticAlgebra.basis (-(cmShift D : ℚ)) 1))
  have hspan (f : Fin 2 ≃ Fin 2) (z : CMField D) :
      z ∈ Submodule.span ℤ (Set.range (b.reindex f)) ↔ z ∈ (I : Set (CMField D)) := by
    rw [Module.Basis.coe_reindex, f.symm.surjective.range_comp]
    dsimp only [b]
    rw [Module.Basis.coe_reindex, (b₀.indexEquiv
      (QuadraticAlgebra.basis (-(cmShift D : ℚ)) 1)).symm.surjective.range_comp]
    exact mem_span_basisOfFractionalIdeal _
  by_cases h : 0 < (cmComplexEmbedding D (b 1) / cmComplexEmbedding D (b 0)).im
  · exact ⟨b.reindex (Equiv.refl _), hspan _, by simpa using h⟩
  · refine ⟨b.reindex (Equiv.swap 0 1), hspan _, ?_⟩
    have hn := lt_of_le_of_ne (not_lt.mp h) (cmRatio_im_ne_zero D b)
    simp only [Module.Basis.reindex_apply, Equiv.symm_swap, Equiv.swap_apply_left,
      Equiv.swap_apply_right]
    rw [← inv_div, Complex.inv_im]
    exact div_pos (neg_pos.mpr hn) (Complex.normSq_pos.mpr (fun hzero ↦
      (cmRatio_im_ne_zero D b) (by rw [hzero]; simp)))

private noncomputable def cmFractionalBasisEquiv (D : ℕ) (I : CMFractionalIdeal D)
    (b : Module.Basis (Fin 2) ℚ (CMField D))
    (hb : ∀ z : CMField D, z ∈ Submodule.span ℤ (Set.range b) ↔ z ∈ (I : Set (CMField D))) :
    (Fin 2 → ℤ) ≃ (I : FractionalIdeal (𝓞 (CMField D))⁰ (CMField D)) := by
  have hrange : Set.range b = {b 1, b 0} := by
    ext x
    simp [Set.mem_range, Fin.exists_fin_two, eq_comm, or_comm]
  have hb' (z : CMField D) : z ∈ (I : Set (CMField D)) ↔ ∃ m n : ℤ, m • b 1 + n • b 0 = z := by
    rw [← hb, hrange, Submodule.mem_span_pair]
  refine Equiv.ofBijective (fun v ↦ ⟨v 0 • b 1 + v 1 • b 0, (hb' _).mpr ⟨v 0, v 1, rfl⟩⟩)
    ⟨?_, ?_⟩
  · intro v w h
    have hval : v 0 • b 1 + v 1 • b 0 = w 0 • b 1 + w 1 • b 0 := congrArg Subtype.val h
    funext i
    fin_cases i
    · have hr := congrArg (fun z ↦ b.repr z 1) hval
      simp only [map_add, map_zsmul, Finsupp.add_apply, Finsupp.smul_apply,
        Module.Basis.repr_self] at hr
      simpa using hr
    · have hr := congrArg (fun z ↦ b.repr z 0) hval
      simp only [map_add, map_zsmul, Finsupp.add_apply, Finsupp.smul_apply,
        Module.Basis.repr_self] at hr
      simpa using hr
  · intro z
    obtain ⟨m, n, hmn⟩ := (hb' z).mp z.2
    exact ⟨![m, n], Subtype.ext hmn⟩

private theorem cmLatticeG_eq_scaled_eisenstein (D : ℕ) (I : CMFractionalIdeal D)
    (b : Module.Basis (Fin 2) ℚ (CMField D))
    (hb : ∀ z : CMField D, z ∈ Submodule.span ℤ (Set.range b) ↔ z ∈ (I : Set (CMField D)))
    (hi : 0 < ((cmComplexEmbedding D (b 1)) / (cmComplexEmbedding D (b 0))).im)
    {k : ℕ} (hk : 3 ≤ k) :
    cmLatticeG D I k =
      (cmComplexEmbedding D (b 0) ^ k)⁻¹ * (2 * riemannZeta k * ModularForm.E hk ⟨_, hi⟩) := by
  let e := cmFractionalBasisEquiv D I b hb
  let w₀ := cmComplexEmbedding D (b 0)
  let z : UpperHalfPlane := ⟨cmComplexEmbedding D (b 1) / w₀, hi⟩
  have hw : w₀ ≠ 0 := fun h ↦
    b.ne_zero 0 ((cmComplexEmbedding D).injective (h.trans (map_zero _).symm))
  have he (v : Fin 2 → ℤ) : cmComplexEmbedding D (e v : CMField D) =
      w₀ * (v 0 * (z : ℂ) + v 1) := by
    change cmComplexEmbedding D (v 0 • b 1 + v 1 • b 0) = _
    rw [map_add, map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul]
    change _ = w₀ * (v 0 * (cmComplexEmbedding D (b 1) / w₀) + v 1)
    field_simp [hw]
    ring
  calc
    _ = ∑' v, ((cmComplexEmbedding D (e v : CMField D)) ^ k)⁻¹ :=
      (e.tsum_eq fun w ↦ (cmComplexEmbedding D (w : CMField D) ^ k)⁻¹).symm
    _ = (w₀ ^ k)⁻¹ * ∑' v : Fin 2 → ℤ, EisensteinSeries.eisSummand k v z := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro v
      rw [he, EisensteinSeries.eisSummand, zpow_neg, zpow_natCast, mul_pow, mul_inv_rev, mul_comm]
    _ = _ := by
      rw [tsum_eisSummand_eq_riemannZeta_mul_eisensteinSeries hk z]
      change _ = (w₀ ^ k)⁻¹ * (2 * riemannZeta k *
        ((1 / 2 : ℂ) * eisensteinSeries (N := 1) 0 k z))
      ring

private theorem riemannZeta_four : riemannZeta 4 = (Real.pi : ℂ) ^ 4 / 90 := by
  have h := riemannZeta_two_mul_nat (k := 2) (by decide)
  have hB : bernoulli 4 = -1 / 30 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by decide)]
    simpa only [neg_div, one_div] using bernoulli'_four
  norm_num [hB, Nat.factorial] at h ⊢
  linear_combination h

private theorem riemannZeta_six : riemannZeta 6 = (Real.pi : ℂ) ^ 6 / 945 := by
  have h := riemannZeta_two_mul_nat (k := 3) (by decide)
  have hB : bernoulli 6 = 1 / 42 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_def]
    have h5 : bernoulli' 5 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by decide)
    have h62 : Nat.choose 6 2 = 15 := by decide
    have h63 : Nat.choose 6 3 = 20 := by decide
    have h64 : Nat.choose 6 4 = 15 := by decide
    have h65 : Nat.choose 6 5 = 6 := by decide
    norm_num [Finset.sum_range_succ, h5, h62, h63, h64, h65]
  norm_num [hB, Nat.factorial] at h ⊢
  linear_combination h

private theorem cmLattice_invariants_eq (D : ℕ) (I : CMFractionalIdeal D)
    (b : Module.Basis (Fin 2) ℚ (CMField D))
    (hb : ∀ z : CMField D, z ∈ Submodule.span ℤ (Set.range b) ↔ z ∈ (I : Set (CMField D)))
    (hi : 0 < ((cmComplexEmbedding D (b 1)) / (cmComplexEmbedding D (b 0))).im) :
    let z : UpperHalfPlane := ⟨_, hi⟩
    ∃ c : ℂ, c ≠ 0 ∧
      (60 * cmLatticeG D I 4) ^ 3 = c * ModularForm.E₄ z ^ 3 ∧
      27 * (140 * cmLatticeG D I 6) ^ 2 = c * ModularForm.E₆ z ^ 2 := by
  let w := cmComplexEmbedding D (b 0)
  let z : UpperHalfPlane := ⟨cmComplexEmbedding D (b 1) / w, hi⟩
  let c : ℂ := (64 / 27) * (Real.pi : ℂ) ^ 12 / w ^ 12
  have hw : w ≠ 0 := fun h ↦
    b.ne_zero 0 ((cmComplexEmbedding D).injective (h.trans (map_zero _).symm))
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hc : c ≠ 0 := by
    dsimp only [c]
    exact div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hp)) (pow_ne_zero _ hw)
  have h4 := cmLatticeG_eq_scaled_eisenstein D I b hb hi (k := 4) (by decide)
  have h6 := cmLatticeG_eq_scaled_eisenstein D I b hb hi (k := 6) (by decide)
  change cmLatticeG D I 4 = (w ^ 4)⁻¹ * (2 * riemannZeta 4 * ModularForm.E₄ z) at h4
  change cmLatticeG D I 6 = (w ^ 6)⁻¹ * (2 * riemannZeta 6 * ModularForm.E₆ z) at h6
  rw [riemannZeta_four] at h4
  rw [riemannZeta_six] at h6
  have hg₂ : (60 * cmLatticeG D I 4) ^ 3 = c * ModularForm.E₄ z ^ 3 := by
    rw [h4]
    dsimp only [c]
    field_simp [hw]
    ring
  have hg₃ : 27 * (140 * cmLatticeG D I 6) ^ 2 = c * ModularForm.E₆ z ^ 2 := by
    rw [h6]
    dsimp only [c]
    field_simp [hw]
    ring
  exact ⟨c, hc, hg₂, hg₃⟩

/-- For a positively oriented integral basis, the lattice invariant is `E₄³ / Δ`
at the ratio of the basis periods. -/
theorem cmLatticeJ_eq_modularJ (D : ℕ) (I : CMFractionalIdeal D)
    (b : Module.Basis (Fin 2) ℚ (CMField D))
    (hb : ∀ z : CMField D, z ∈ Submodule.span ℤ (Set.range b) ↔ z ∈ (I : Set (CMField D)))
    (hi : 0 < ((cmComplexEmbedding D (b 1)) / (cmComplexEmbedding D (b 0))).im) :
    let z : UpperHalfPlane := ⟨_, hi⟩
    cmLatticeJ D I = ModularForm.E₄ z ^ 3 / ModularForm.discriminant z := by
  obtain ⟨c, hc, hg₂, hg₃⟩ := cmLattice_invariants_eq D I b hb hi
  dsimp only
  unfold cmLatticeJ
  dsimp only
  rw [hg₂, hg₃, ← mul_sub, mul_left_comm (1728 : ℂ), mul_div_mul_left _ _ hc,
    ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq, div_div_eq_mul_div, mul_comm (1728 : ℂ)]

/-- Every ideal-class singular modulus is a value of the normalized modular invariant. -/
theorem exists_cmClassJ_eq_modularJ (D : ℕ) (A : ClassGroup (𝓞 (CMField D))) :
    ∃ z : UpperHalfPlane, cmClassJ D A = ModularForm.E₄ z ^ 3 / ModularForm.discriminant z := by
  obtain ⟨I, rfl⟩ := cmClassMap_surjective D A
  obtain ⟨b, hb, hi⟩ := exists_cmFractionalBasis D I
  exact ⟨⟨_, hi⟩, (cmClassJ_mk D I).trans (cmLatticeJ_eq_modularJ D I b hb hi)⟩

/-- The nonsingular Weierstrass model attached to the complex ideal lattice, using
`y = ℘'/2` and `x = ℘`. -/
noncomputable def cmLatticeCurve (D : ℕ) (I : CMFractionalIdeal D) : WeierstrassCurve ℂ where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := -(60 * cmLatticeG D I 4) / 4
  a₆ := -(140 * cmLatticeG D I 6) / 4

instance (D : ℕ) (I : CMFractionalIdeal D) : (cmLatticeCurve D I).IsShortNF :=
  ⟨rfl, rfl, rfl⟩

/-- The lattice Weierstrass discriminant is the denominator in the classical `j` formula. -/
theorem cmLatticeCurve_discr (D : ℕ) (I : CMFractionalIdeal D) :
    (cmLatticeCurve D I).Δ = (60 * cmLatticeG D I 4) ^ 3 - 27 * (140 * cmLatticeG D I 6) ^ 2 := by
  rw [WeierstrassCurve.Δ_of_isShortNF]
  dsimp [cmLatticeCurve]
  ring

instance (D : ℕ) (I : CMFractionalIdeal D) : (cmLatticeCurve D I).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero, cmLatticeCurve_discr]
  obtain ⟨b, hb, hi⟩ := exists_cmFractionalBasis D I
  obtain ⟨c, hc, hg₂, hg₃⟩ := cmLattice_invariants_eq D I b hb hi
  rw [hg₂, hg₃, ← mul_sub]
  refine mul_ne_zero hc ?_
  intro hz
  apply ModularForm.discriminant_ne_zero ⟨_, hi⟩
  rw [ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq, hz, zero_div]

/-- The algebraic `j` of the lattice Weierstrass equation is the analytic lattice invariant. -/
theorem cmLatticeCurve_j (D : ℕ) (I : CMFractionalIdeal D) :
    (cmLatticeCurve D I).j = cmLatticeJ D I := by
  rw [WeierstrassCurve.j_eq, WeierstrassCurve.c₄_of_isShortNF, cmLatticeCurve_discr]
  dsimp [cmLatticeCurve, cmLatticeJ]
  ring

/-- Each singular modulus is a root of the complex product. -/
theorem cmClassPolynomial_isRoot (D : ℕ) (A : ClassGroup (𝓞 (CMField D))) :
    (cmClassPolynomial D).IsRoot (cmClassJ D A) := by
  classical
  unfold Polynomial.IsRoot cmClassPolynomial
  rw [Polynomial.eval_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ A)
  simp

end NewmanParity
