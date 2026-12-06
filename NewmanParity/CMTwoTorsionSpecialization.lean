import NewmanParity.CMEndomorphismCommutative
import Mathlib.RingTheory.Valuation.Integral

/-!
# Actual geometric two-torsion at the ordinary place

For a nonidentity point killed by doubling on `y²+a*x*y+y=x³` in
characteristic zero, the reciprocal abscissa `t=1/x` satisfies
`t(t+a)²+4=0`. The polynomial is monic, so these roots are integral at
the place above two. The two possible residues are `0` and `ā`, and the
root above `0` is unique. Its point specializes to the identity. A root
above `ā` gives a lift of the nonidentity residue two-torsion point.
These are assertions about geometric points, not finite flat group schemes.
-/

open IsLocalRing Polynomial WeierstrassCurve

namespace NewmanParity

private theorem exists_eval_zero_residue_eq {L : Type*} [Field L] [IsAlgClosed L]
    (A : ValuationSubring L) {p : A[X]} (hp : p.Monic)
    {b : ResidueField A} (hb : (p.map (residue A)).eval b = 0) :
    ∃ z : A, p.eval z = 0 ∧ residue A z = b := by
  have hs' : (p.map A.subtype).Splits := IsAlgClosed.splits _
  have hs : p.Splits := by
    apply hs'.of_splits_map_of_injective Subtype.val_injective
    intro z hz
    have hroot := (mem_roots ((hp.map A.subtype).ne_zero)).mp hz
    have hi : IsIntegral A z := ⟨p, hp, by
      change p.aeval z = 0
      rw [← eval_map_algebraMap]
      exact hroot⟩
    have hm := (A.valuation_le_one_iff z).mp
      ((ValuationRing.integers A L).isIntegral_iff_v_le_one.mp hi)
    exact ⟨⟨z, hm⟩, rfl⟩
  have hmem : b ∈ (p.map (residue A)).roots := (mem_roots ((hp.map _).ne_zero)).2 hb
  rw [hs.roots_map_of_ne_zero (hp.map _).ne_zero] at hmem
  obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hmem
  exact ⟨z, (mem_roots hp.ne_zero).mp hz, rfl⟩

/-- Reciprocal abscissae of the nonidentity two-torsion on the good model. -/
noncomputable def twoReductionTorsionPolynomial {R : Type*} [CommRing R] (a : R) : R[X] :=
  X * (X + C a) ^ 2 + C 4

private theorem twoReductionTorsionPolynomial_monic {R : Type*} [CommRing R]
    (a : R) : (twoReductionTorsionPolynomial a).Monic := by
  unfold twoReductionTorsionPolynomial
  monicity!

@[simp] theorem eval_twoReductionTorsionPolynomial {R : Type*} [CommRing R] (a t : R) :
    (twoReductionTorsionPolynomial a).eval t = t * (t + a)^2 + 4 := by
  simp [twoReductionTorsionPolynomial]

@[simp] theorem map_twoReductionTorsionPolynomial {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (a : R) :
    (twoReductionTorsionPolynomial a).map f = twoReductionTorsionPolynomial (f a) := by
  simp [twoReductionTorsionPolynomial, map_ofNat]

private theorem twoReductionModel_affine_two_torsion {L : Type*} [Field L] [DecidableEq L]
    [CharZero L] (a : L) {x y : L} (h : (twoReductionModel a).toAffine.Nonsingular x y)
    (hP : (2 : ℕ) • Affine.Point.some x y h = 0) :
    x ≠ 0 ∧ y = -(a * x + 1) / 2 ∧
      (twoReductionTorsionPolynomial a).eval x⁻¹ = 0 := by
  rw [two_nsmul_some_eq_zero_iff] at hP
  simp only [Affine.negY, twoReductionModel, toAffine] at hP
  have he := h.1
  simp only [Affine.equation_iff, twoReductionModel, toAffine, zero_mul, add_zero] at he
  have hxy : 2 * y + (a * x + 1) = 0 := by linear_combination -hP
  have hc : 4 * x ^ 3 + (a * x + 1) ^ 2 = 0 := by
    linear_combination (2 * y + (a * x + 1)) * hxy - 4 * he
  have hx : x ≠ 0 := by intro hz; norm_num [hz] at hc
  refine ⟨hx, ?_, ?_⟩
  · apply (eq_div_iff (by norm_num : (2 : L) ≠ 0)).2
    linear_combination hxy
  · rw [eval_twoReductionTorsionPolynomial]
    field_simp
    linear_combination hc

private theorem twoReductionModel_affine_of_two_torsion_root {L : Type*}
    [Field L] [DecidableEq L] [CharZero L] (a t : L) [(twoReductionModel a).IsElliptic]
    (ht : (twoReductionTorsionPolynomial a).eval t = 0) :
    ∃ h : (twoReductionModel a).toAffine.Nonsingular t⁻¹ (-(a * t⁻¹ + 1) / 2),
      (2 : ℕ) • Affine.Point.some _ _ h = 0 := by
  rw [eval_twoReductionTorsionPolynomial] at ht
  have ht0 : t ≠ 0 := by intro hz; norm_num [hz] at ht
  have h : (twoReductionModel a).toAffine.Nonsingular t⁻¹ (-(a * t⁻¹ + 1) / 2) := by
    apply Affine.equation_iff_nonsingular.mp
    simp only [Affine.equation_iff, twoReductionModel, toAffine, zero_mul, add_zero]
    field_simp
    linear_combination -ht
  refine ⟨h, ?_⟩
  rw [two_nsmul_some_eq_zero_iff]
  simp only [Affine.negY, twoReductionModel, toAffine]
  ring

private theorem twoReductionModel_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (a : R) : (twoReductionModel a).map f = twoReductionModel (f a) := by
  ext <;> simp [twoReductionModel]

section Specialization

variable {L : Type*} [Field L] [DecidableEq L] [IsAlgClosed L] [CharZero L]
variable (A : ValuationSubring L) [DecidableEq (ResidueField A)] [CharP (ResidueField A) 2]
variable (a : A)

local notation "W" => twoReductionModel a
local notation "W₀" => WeierstrassCurve.map W A.subtype
local notation "W₂" => WeierstrassCurve.map W (residue A)
local notation "G" => Affine.Point (toAffine W₀)
local notation "H" => Affine.Point (toAffine W₂)

omit [DecidableEq L] [IsAlgClosed L] [CharZero L]
  [DecidableEq (ResidueField A)] [CharP (ResidueField A) 2] in
private theorem twoReductionTorsionPolynomial_simple_residue_root
    (ha : residue A a ≠ 0) {t u : A}
    (ht : (twoReductionTorsionPolynomial a).eval t = 0) (hrt : residue A t = 0)
    (hu : (twoReductionTorsionPolynomial a).eval u = 0) (hru : residue A u = 0) : t = u := by
  rw [eval_twoReductionTorsionPolynomial] at ht hu
  let k := t^2 + t*u + u^2 + 2*a*(t+u) + a^2
  have hk : residue A k = (residue A a)^2 := by simp [k, hrt, hru]
  have hk0 : k ≠ 0 := by
    intro h
    exact pow_ne_zero 2 ha (by simpa [h] using hk.symm)
  apply sub_eq_zero.mp
  have htk : (t - u) * k = 0 := by dsimp only [k]; linear_combination ht - hu
  exact (mul_eq_zero.mp htk).resolve_right hk0

omit [CharP (ResidueField A) 2] in
private theorem exists_twoTorsionPoint_of_residue_root
    (hΔ : WeierstrassCurve.Δ W₂ ≠ 0) {b : ResidueField A}
    (hb : ((twoReductionTorsionPolynomial a).map (residue A)).eval b = 0) :
    ∃ P : G, P ≠ 0 ∧ (2 : ℕ) • P = 0 ∧ (reduceHom hΔ P = 0 ↔ b = 0) := by
  obtain ⟨t, ht, rfl⟩ := exists_eval_zero_residue_eq A (twoReductionTorsionPolynomial_monic a) hb
  have he : (twoReductionTorsionPolynomial (a : L)).eval (t : L) = 0 := by
    change (twoReductionTorsionPolynomial (A.subtype a)).eval (A.subtype t) = 0
    rw [← map_twoReductionTorsionPolynomial A.subtype a, eval_map, eval₂_at_apply, ht, map_zero]
  have htt : (t : L) ≠ 0 := by intro h; norm_num [h] at he
  have hΔ₀ : IsUnit (WeierstrassCurve.Δ W) := (map_residue_Δ_ne_zero_iff W).mp hΔ
  have : WeierstrassCurve.IsElliptic W := ⟨hΔ₀⟩
  have hW : WeierstrassCurve.IsElliptic W₀ := inferInstance
  have : (twoReductionModel (a : L)).IsElliptic := twoReductionModel_map A.subtype a ▸ hW
  let x : L := (t : L)⁻¹
  let y : L := -((a : L) * x + 1) / 2
  have hxy : ∃ hns : Affine.Nonsingular (toAffine W₀) x y,
      (2 : ℕ) • Affine.Point.some x y hns = 0 := by
    rw [twoReductionModel_map]
    exact twoReductionModel_affine_of_two_torsion_root (a : L) (t : L) he
  obtain ⟨hns, hP⟩ := hxy
  let P : G := .some x y hns
  refine ⟨P, Affine.Point.some_ne_zero _, hP, ?_⟩
  have hmem : x ∉ A ↔ residue A t = 0 := by
    rw [residue_eq_zero_iff, ← ValuationSubring.coe_mem_nonunits_iff (A := A)]
    simpa only [x, inv_inv] using
      ((A.inv_mem_nonunits_iff (x := x)).trans (or_iff_right (inv_ne_zero htt))).symm
  change reducePoint hΔ (.some x y hns) = 0 ↔ _
  rw [← hmem]
  by_cases hx : x ∈ A
  · rw [reducePoint_some_of_mem hΔ hns hx]
    simp only [not_true_eq_false, hx, iff_false]
    exact Affine.Point.some_ne_zero _
  · rw [reducePoint_some_of_notMem hΔ hns hx]
    simp [hx]

omit [DecidableEq L] [IsAlgClosed L] [CharZero L] [DecidableEq (ResidueField A)] in
private theorem twoReductionTorsionPolynomial_residue_roots
    {b : ResidueField A} (hb : b = 0 ∨ b = residue A a) :
    ((twoReductionTorsionPolynomial a).map (residue A)).eval b = 0 := by
  have htwo : (2 : ResidueField A) = 0 := CharP.cast_eq_zero _ 2
  rw [map_twoReductionTorsionPolynomial, eval_twoReductionTorsionPolynomial,
    show (4 : ResidueField A) = 0 by linear_combination 2 * htwo, add_zero]
  rcases hb with rfl | rfl
  · exact zero_mul _
  · rw [← two_mul, htwo, zero_mul, zero_pow (by decide), mul_zero]

omit [IsAlgClosed L] [DecidableEq (ResidueField A)] [CharP (ResidueField A) 2] in
private theorem of_affine_twoTorsion
    {x y : L} (h : Affine.Nonsingular (toAffine W₀) x y)
    (hP : (2 : ℕ) • Affine.Point.some x y h = 0) :
    x ≠ 0 ∧ y = -((a : L) * x + 1) / 2 ∧
      ∃ t : A, (t : L) = x⁻¹ ∧ (twoReductionTorsionPolynomial a).eval t = 0 := by
  have hh : ∀ h' : Affine.Nonsingular (toAffine W₀) x y,
      (2 : ℕ) • Affine.Point.some x y h' = 0 →
        x ≠ 0 ∧ y = -((a : L) * x + 1) / 2 ∧
          (twoReductionTorsionPolynomial (a : L)).eval x⁻¹ = 0 := by
    rw [twoReductionModel_map]
    exact fun h' h₂ ↦ twoReductionModel_affine_two_torsion _ h' h₂
  obtain ⟨hx, hy, hp⟩ := hh h hP
  have hroot : (Polynomial.map A.subtype (twoReductionTorsionPolynomial a)).eval x⁻¹ = 0 := by
    rw [map_twoReductionTorsionPolynomial]
    exact hp
  have hi : IsIntegral A x⁻¹ := ⟨_, twoReductionTorsionPolynomial_monic a, by
    change (twoReductionTorsionPolynomial a).aeval x⁻¹ = 0
    rw [← eval_map_algebraMap]
    exact hroot⟩
  have hxmem : x⁻¹ ∈ A := (A.valuation_le_one_iff x⁻¹).mp
    ((ValuationRing.integers A L).isIntegral_iff_v_le_one.mp hi)
  let t : A := ⟨x⁻¹, hxmem⟩
  refine ⟨hx, hy, t, rfl, A.subtype_injective ?_⟩
  rw [← eval₂_at_apply, ← eval_map, map_zero]
  exact hroot

/-- On the actual points killed by doubling, the kernel of reduction consists
of the identity and one nonidentity point. -/
theorem twoReductionModel_exists_collapsing_twoTorsion
    (hΔ : WeierstrassCurve.Δ W₂ ≠ 0) (ha : residue A a ≠ 0) :
    ∃ C : G, C ≠ 0 ∧ (2 : ℕ) • C = 0 ∧ reduceHom hΔ C = 0 ∧
      ∀ P : G, (2 : ℕ) • P = 0 → reduceHom hΔ P = 0 → P = 0 ∨ P = C := by
  obtain ⟨C, hC, h₂C, hρC⟩ := exists_twoTorsionPoint_of_residue_root A a hΔ
    (twoReductionTorsionPolynomial_residue_roots A a (b := 0) (Or.inl rfl))
  have hC' := hρC.mpr rfl
  refine ⟨C, hC, h₂C, hC', ?_⟩
  have info {x y : L} (h : Affine.Nonsingular (toAffine W₀) x y)
      (h₂ : (2 : ℕ) • Affine.Point.some x y h = 0)
      (hρ : reduceHom hΔ (Affine.Point.some x y h) = 0) :
      y = -((a : L) * x + 1) / 2 ∧
        ∃ t : A, (t : L) = x⁻¹ ∧ (twoReductionTorsionPolynomial a).eval t = 0 ∧
          residue A t = 0 := by
    obtain ⟨hx, hy, t, hxt, ht⟩ := of_affine_twoTorsion A a h h₂
    refine ⟨hy, t, hxt, ht, ?_⟩
    have hn : x ∉ A := by
      intro hmem
      change reducePoint hΔ (.some x y h) = 0 at hρ
      rw [reducePoint_some_of_mem hΔ h hmem] at hρ
      exact Affine.Point.some_ne_zero _ hρ
    rw [residue_eq_zero_iff, ← ValuationSubring.coe_mem_nonunits_iff (A := A), hxt]
    exact A.inv_mem_nonunits_iff.mpr (Or.inr hn)
  cases C with
  | zero => exact (hC rfl).elim
  | some u v h =>
    rintro (_ | ⟨x, y, h'⟩) h₂P hρP
    · exact Or.inl rfl
    · obtain ⟨hv, t, htu, ht, hrt⟩ := info h h₂C hC'
      obtain ⟨hy, s, hsx, hs, hrs⟩ := info h' h₂P hρP
      have he := twoReductionTorsionPolynomial_simple_residue_root A a ha ht hrt hs hrs
      have hxu : x = u := inv_injective (hsx.symm.trans (he.symm ▸ htu))
      right
      rw [Affine.Point.some.injEq]
      exact ⟨hxu, by rw [hy, hv, hxu]⟩

omit [DecidableEq L] [IsAlgClosed L] [CharZero L] in
/-- The mapped ordinary model has precisely one nonidentity point killed by doubling. -/
theorem twoReductionModel_residue_twoTorsion
    (hΔ : WeierstrassCurve.Δ W₂ ≠ 0) (ha : residue A a ≠ 0)
    [IsAlgClosed (ResidueField A)] :
    ∃ T : H, T ≠ 0 ∧ (2 : ℕ) • T = 0 ∧
      ∀ Q : H, (2 : ℕ) • Q = 0 → Q = 0 ∨ Q = T := by
  have hE : WeierstrassCurve.IsElliptic W₂ := ⟨isUnit_iff_ne_zero.mpr hΔ⟩
  have : (twoReductionModel (residue A a)).IsElliptic :=
    twoReductionModel_map (residue A) a ▸ hE
  rw [twoReductionModel_map]
  exact twoReductionModel_two_torsion (residue A a) ha

/-- Every actual residue point killed by doubling lifts to a generic point
killed by doubling on the ordinary model. -/
theorem twoReductionModel_reduceHom_surjOn_twoTorsion
    (hΔ : WeierstrassCurve.Δ W₂ ≠ 0) (ha : residue A a ≠ 0)
    [IsAlgClosed (ResidueField A)] :
    Set.SurjOn (reduceHom hΔ) {P : G | (2 : ℕ) • P = 0} {P : H | (2 : ℕ) • P = 0} := by
  obtain ⟨T, _, _, hT⟩ := twoReductionModel_residue_twoTorsion A a hΔ ha
  obtain ⟨P, _, h₂P, hρP⟩ := exists_twoTorsionPoint_of_residue_root A a hΔ
    (twoReductionTorsionPolynomial_residue_roots A a (Or.inr rfl))
  have h₂ρP : (2 : ℕ) • reduceHom hΔ P = 0 := by rw [← map_nsmul, h₂P, map_zero]
  have hPT := (hT _ h₂ρP).resolve_left (fun h ↦ ha (hρP.mp h))
  intro Q hQ
  rcases hT Q hQ with rfl | rfl
  · exact ⟨0, nsmul_zero _, map_zero _⟩
  · exact ⟨P, h₂P, hPT⟩

end Specialization

end NewmanParity
