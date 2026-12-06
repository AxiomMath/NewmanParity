
import NewmanParity.SingularModuli
import Mathlib.AlgebraicGeometry.EllipticCurve.IsomOfJ
import Definitions.Def_PeriodPair_Uniformization
import Theorems.Thm_PeriodPair_discriminant_ne_zero
import Theorems.Thm_PeriodPair_scale_lattice_eq_of_pow_four_eq_one_or_g2_eq_zero

/-!
# Period pairs of the ideal-class lattices

Translate the ideal-indexed lattice sums into period-pair indexing, and identify
complex homothety of these lattices with ideal equivalence in the CM field.
-/


open scoped nonZeroDivisors PeriodPair
open NumberField

namespace NewmanParity

noncomputable section

/-- An integral ideal basis gives the period-pair presentation of all its lattice sums. -/
theorem exists_cmPeriodPair (D : ℕ) (I : CMFractionalIdeal D) :
    ∃ L : PeriodPair, (∀ k : ℕ, L.G k = cmLatticeG D I k) ∧
      ∀ z : ℂ, z ∈ L.lattice ↔ ∃ (x : CMField D),
        x ∈ (I : Set (CMField D)) ∧ cmComplexEmbedding D x = z := by
  obtain ⟨b, hb, hi⟩ := exists_cmFractionalBasis D I
  let f := cmComplexEmbedding D
  have hw : f (b 0) ≠ 0 := fun h ↦ b.ne_zero 0 (f.injective (h.trans (map_zero _).symm))
  let τ : UpperHalfPlane := ⟨f (b 1) / f (b 0), hi⟩
  let u : ℂˣ := Units.mk0 (f (b 0)) hw
  let L := (PeriodPair.ofTau τ).scale u
  have hω₁ : L.ω₁ = f (b 1) := by
    change f (b 0) * (f (b 1) / f (b 0)) = _
    rw [mul_comm, div_mul_cancel₀ _ hw]
  have hω₂ : L.ω₂ = f (b 0) := mul_one _
  have hf (z : ℂ) : z ∈ L.lattice ↔ ∃ x ∈ (I : Set (CMField D)), f x = z := by
    change z ∈ Submodule.span ℤ {L.ω₁, L.ω₂} ↔ _
    rw [hω₁, hω₂, Submodule.mem_span_pair]
    have hpair : Set.range b = {b 1, b 0} := by
      ext x
      simp [Set.mem_range, Fin.exists_fin_two, eq_comm, or_comm]
    simp only [← hb, hpair, Submodule.mem_span_pair]
    constructor
    · rintro ⟨m, n, rfl⟩
      exact ⟨m • b 1 + n • b 0, ⟨m, n, rfl⟩, by simp⟩
    · rintro ⟨x, ⟨m, n, rfl⟩, rfl⟩
      exact ⟨m, n, by simp⟩
  let e : (I : FractionalIdeal (𝓞 (CMField D))⁰ (CMField D)) ≃ L.lattice :=
    Equiv.ofBijective (fun x ↦ ⟨f x, (hf _).mpr ⟨x, x.property, rfl⟩⟩)
      ⟨fun x y h ↦ Subtype.ext (f.injective (congrArg Subtype.val h)), fun z ↦ by
        obtain ⟨x, hx, h⟩ := (hf z).mp z.property
        exact ⟨⟨x, hx⟩, Subtype.ext h⟩⟩
  have hG (n : ℕ) : L.G n = cmLatticeG D I n := by
    exact (e.tsum_eq (fun z : L.lattice ↦ ((z : ℂ) ^ n)⁻¹)).symm
  exact ⟨L, hG, hf⟩


private theorem periodPair_isShortNF (L : PeriodPair) : L.weierstrassCurve.IsShortNF :=
  ⟨rfl, rfl, rfl⟩

/-- The lattice equation of a period pair is elliptic. -/
theorem periodPair_isElliptic (L : PeriodPair) : L.weierstrassCurve.IsElliptic :=
  ⟨isUnit_iff_ne_zero.mpr (L.discriminant_ne_zero.weierstrassCurve_Δ_ne_zero)⟩

/-- The algebraic invariant of a lattice equation equals its analytic invariant. -/
theorem periodPair_j (L : PeriodPair) [L.weierstrassCurve.IsElliptic] :
    L.weierstrassCurve.j = L.jLattice := by
  rw [WeierstrassCurve.j_eq, ← div_eq_inv_mul, L.jLattice_eq_c₄_pow_three_div_Δ]

/-- Equality of lattice invariants gives homothety of the lattices. The scalar is
obtained from the change of variables between the corresponding curves. -/
theorem exists_scale_lattice_eq_of_jLattice_eq (L M : PeriodPair) (h : L.jLattice = M.jLattice) :
    ∃ u : ℂˣ, (L.scale u).lattice = M.lattice := by
  let := periodPair_isShortNF L
  let := periodPair_isShortNF M
  let := periodPair_isElliptic L
  let := periodPair_isElliptic M
  obtain ⟨C, hC⟩ := WeierstrassCurve.exists_variableChange_of_j_eq L.weierstrassCurve
    M.weierstrassCurve ((periodPair_j L).trans (h.trans (periodPair_j M).symm))
  refine ⟨C.u, PeriodPair.lattice_eq_of_g2_eq_of_g3_eq _ _ ?_ ?_⟩
  · have hc := congrArg WeierstrassCurve.c₄ hC
    rw [WeierstrassCurve.variableChange_c₄, L.weierstrassCurve_c₄, M.weierstrassCurve_c₄,
      Units.val_inv_eq_inv_val, inv_pow] at hc
    rw [P2MW.S_PeriodPair_scale_lattice_eq_of_pow_four_eq_one_or_g2_eq_zero.PeriodPair.ScaleUnits.g₂_scale]
    linear_combination (1 / 12 : ℂ) * hc
  · have hc := congrArg WeierstrassCurve.c₆ hC
    rw [WeierstrassCurve.variableChange_c₆, WeierstrassCurve.c₆_of_isShortNF,
      WeierstrassCurve.c₆_of_isShortNF, L.weierstrassCurve_a₆, M.weierstrassCurve_a₆,
      Units.val_inv_eq_inv_val, inv_pow] at hc
    rw [P2MW.S_PeriodPair_scale_lattice_eq_of_pow_four_eq_one_or_g2_eq_zero.PeriodPair.ScaleUnits.g₃_scale]
    linear_combination (1 / 216 : ℂ) * hc

/-- Membership in the scaled lattice is scaled membership in the original lattice. -/
theorem mem_periodPair_scale_iff (L : PeriodPair) (u : ℂˣ) (z : ℂ) :
    z ∈ (L.scale u).lattice ↔ ∃ x ∈ L.lattice, (u : ℂ) * x = z := by
  change z ∈ Submodule.span ℤ {(u : ℂ) * L.ω₁, (u : ℂ) * L.ω₂} ↔
    ∃ x ∈ Submodule.span ℤ {L.ω₁, L.ω₂}, (u : ℂ) * x = z
  simp only [Submodule.mem_span_pair, zsmul_eq_mul]
  constructor
  · rintro ⟨m, n, rfl⟩
    exact ⟨_, ⟨m, n, rfl⟩, by ring⟩
  · rintro ⟨_, ⟨m, n, rfl⟩, rfl⟩
    exact ⟨m, n, by ring⟩

/-- A scaled presentation of an ideal lattice has the same `j`-invariant as that ideal. -/
theorem periodPair_jLattice_eq_cmLatticeJ (D : ℕ) (I : CMFractionalIdeal D) (L : PeriodPair)
    (u : ℂˣ) (hL : ∀ z : ℂ, z ∈ L.lattice ↔
      ∃ x ∈ (I : Set (CMField D)), (u : ℂ) * cmComplexEmbedding D x = z) :
    L.jLattice = cmLatticeJ D I := by
  let f := cmComplexEmbedding D
  let e : (I : FractionalIdeal (𝓞 (CMField D))⁰ (CMField D)) ≃ L.lattice :=
    Equiv.ofBijective (fun x ↦ ⟨u * f x, (hL _).mpr ⟨x, x.property, rfl⟩⟩)
      ⟨fun x y h ↦ Subtype.ext (f.injective (mul_left_cancel₀ u.ne_zero (congrArg Subtype.val h))),
        fun z ↦ by
          obtain ⟨x, hx, he⟩ := (hL z).mp z.property
          exact ⟨⟨x, hx⟩, Subtype.ext he⟩⟩
  have hG (k : ℕ) : L.G k = (((u : ℂ) ^ k)⁻¹) * cmLatticeG D I k := by
    calc
      _ = ∑' x : (I : FractionalIdeal (𝓞 (CMField D))⁰ (CMField D)),
          (((u : ℂ) * f x) ^ k)⁻¹ :=
        (e.tsum_eq (fun z : L.lattice ↦ ((z : ℂ) ^ k)⁻¹)).symm
      _ = _ := by
        rw [cmLatticeG, ← tsum_mul_left]
        apply tsum_congr
        intro x
        rw [mul_pow, mul_inv]
  unfold PeriodPair.jLattice PeriodPair.g₂ PeriodPair.g₃ cmLatticeJ
  rw [hG, hG]
  dsimp only
  have h4 : (60 * ((((u : ℂ) ^ 4)⁻¹) * cmLatticeG D I 4)) ^ 3 =
      (((u : ℂ) ^ 12)⁻¹) * (60 * cmLatticeG D I 4) ^ 3 := by
    simp only [mul_pow, ← inv_pow, ← pow_mul]
    ring
  have h6 : (140 * ((((u : ℂ) ^ 6)⁻¹) * cmLatticeG D I 6)) ^ 2 =
      (((u : ℂ) ^ 12)⁻¹) * (140 * cmLatticeG D I 6) ^ 2 := by
    simp only [mul_pow, ← inv_pow, ← pow_mul]
    ring
  rw [h4, h6, mul_left_comm (27 : ℂ), ← mul_sub, mul_left_comm (1728 : ℂ),
    mul_div_mul_left _ _ (inv_ne_zero (pow_ne_zero _ u.ne_zero))]

private theorem cmClass_eq_of_homothetic (D : ℕ) (I J : CMFractionalIdeal D) (u : ℂˣ)
    (h : ∀ z : ℂ, (∃ x ∈ (I : Set (CMField D)), (u : ℂ) * cmComplexEmbedding D x = z) ↔
      ∃ y ∈ (J : Set (CMField D)), cmComplexEmbedding D y = z) :
    ClassGroup.mk (CMField D) I = ClassGroup.mk (CMField D) J := by
  let f := cmComplexEmbedding D
  obtain ⟨a, ha, haI⟩ := FractionalIdeal.exists_ne_zero_mem_isInteger (Units.ne_zero I)
  let x := algebraMap (𝓞 (CMField D)) (CMField D) a
  have hx : x ≠ 0 := (IsFractionRing.injective _ _).ne ha
  obtain ⟨y, _, he⟩ := (h (u * f x)).mp ⟨x, haI, rfl⟩
  have hfy : f y ≠ 0 := he.trans_ne (mul_ne_zero u.ne_zero ((map_ne_zero_iff f f.injective).mpr hx))
  have hy : y ≠ 0 := by
    intro hy
    simp [hy] at hfy
  let v := Units.mk0 (y / x) (div_ne_zero hy hx)
  have hv : f (v : CMField D) = (u : ℂ) := by
    change f (y / x) = _
    have he' : f y = (u : ℂ) * f x := he
    rw [map_div₀ f, he', mul_div_cancel_right₀ _ ((map_ne_zero_iff f f.injective).mpr hx)]
  have huv : toPrincipalIdeal (𝓞 (CMField D)) (CMField D) v * I = J := by
    apply Units.ext
    ext b
    rw [Units.val_mul, coe_toPrincipalIdeal, FractionalIdeal.mem_singleton_mul]
    constructor
    · rintro ⟨c, hc, rfl⟩
      obtain ⟨d, hd, hd'⟩ := (h (u * f c)).mp ⟨c, hc, rfl⟩
      have hdc : d = (v : CMField D) * c := by
        apply f.injective
        change f d = f ((v : CMField D) * c)
        rw [map_mul f, hv]
        exact hd'
      rwa [← hdc]
    · intro hb
      obtain ⟨c, hc, hc'⟩ := (h (f b)).mpr ⟨b, hb, rfl⟩
      refine ⟨c, hc, f.injective ?_⟩
      change f b = f ((v : CMField D) * c)
      rw [map_mul f, hv]
      exact hc'.symm
  have hp : ClassGroup.mk (CMField D) (toPrincipalIdeal (𝓞 (CMField D)) (CMField D) v) = 1 := by
    apply ClassGroup.mk_eq_one_iff.mpr
    rw [coe_toPrincipalIdeal, FractionalIdeal.coeToSubmodule_spanSingleton]
    exact ⟨v, rfl⟩
  rw [← huv, map_mul, hp, one_mul]

/-- The singular moduli of distinct ideal classes in a fixed CM field are distinct. -/
theorem cmClassJ_injective (D : ℕ) : Function.Injective (cmClassJ D) := by
  intro A B h
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective A
  obtain ⟨J, rfl⟩ := ClassGroup.mk0_surjective B
  let I' := FractionalIdeal.mk0 (CMField D) I
  let J' := FractionalIdeal.mk0 (CMField D) J
  rw [← ClassGroup.mk_mk0 (CMField D) I, ← ClassGroup.mk_mk0 (CMField D) J] at h ⊢
  rw [cmClassJ_mk, cmClassJ_mk] at h
  obtain ⟨L, _, hL⟩ := exists_cmPeriodPair D I'
  obtain ⟨M, _, hM⟩ := exists_cmPeriodPair D J'
  have hj (Q : PeriodPair) (U : CMFractionalIdeal D)
      (hQ : ∀ z : ℂ, z ∈ Q.lattice ↔ ∃ x ∈ (U : Set (CMField D)), cmComplexEmbedding D x = z) :
      Q.jLattice = cmLatticeJ D U :=
    periodPair_jLattice_eq_cmLatticeJ D U Q 1 (fun z ↦ by simpa using hQ z)
  obtain ⟨u, hu⟩ := exists_scale_lattice_eq_of_jLattice_eq L M ((hj L I' hL).trans
    (h.trans (hj M J' hM).symm))
  apply cmClass_eq_of_homothetic D I' J' u
  intro z
  rw [← hM, ← hu, mem_periodPair_scale_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, (hL _).mpr ⟨x, hx, rfl⟩, rfl⟩
  · rintro ⟨_, hx, rfl⟩
    obtain ⟨b, hb, rfl⟩ := (hL _).mp hx
    exact ⟨b, hb, rfl⟩

end

end NewmanParity
