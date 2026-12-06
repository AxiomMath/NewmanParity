module

public import NewmanParity.LevelSixOrdinaryEta
public import NewmanParity.LevelSixHauptmodulFibers
import all NewmanParity.LevelSixProperAction
import all NewmanParity.LevelSixProjectiveCosets
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Fibers of the ordinary eta coordinate

Equality of ordinary values implies extended equivalence. Off the finite
fixed-value locus of the three nontrivial Atkin–Lehner transforms this
is already ordinary equivalence. The open mapping theorem on the
Hausdorff ordinary quotient gives the same conclusion on that locus.
-/

public section

open Complex UpperHalfPlane ModularGroup Topology Set
open scoped MatrixGroups Manifold

namespace NewmanParity

private theorem gamma0Six_properlyDiscontinuous :
    ProperlyDiscontinuousSMul (CongruenceSubgroup.Gamma0 6) ℍ where
  finite_disjoint_inter_image := by
    intro K L hK hL
    let := sl₂z_properlyDiscontinuous
    exact (ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := SL(2, ℤ)) hK hL).preimage
      Subtype.val_injective.injOn

private theorem gamma0Six_continuousConstSMul :
    ContinuousConstSMul (CongruenceSubgroup.Gamma0 6) ℍ where
  continuous_const_smul γ := by
    let g : levelSixProjectiveGroup := ⟨levelSixGammaPerm γ, levelSixGammaPerm_mem γ⟩
    exact continuous_const_smul g

/-- The genuine quotient by the ordinary level-six group. -/
abbrev LevelSixOrdinaryOrbit := Quotient (MulAction.orbitRel (CongruenceSubgroup.Gamma0 6) ℍ)

private theorem ordinaryOrbit_t2 : T2Space LevelSixOrdinaryOrbit := by
  let := gamma0Six_properlyDiscontinuous
  let := gamma0Six_continuousConstSMul
  infer_instance

/-- The eta quotient on actual ordinary orbits. -/
@[expose] noncomputable def levelSixOrdinaryOrbitEta : LevelSixOrdinaryOrbit → ℂ :=
  Quotient.lift levelSixOrdinaryEta (by
    rintro z w ⟨γ, hγ⟩
    change γ.val • w = z at hγ
    rw [← hγ, levelSixOrdinaryEta_smul _
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (CongruenceSubgroup.Gamma0_mem.mp γ.property))])

/-- On upper-half-plane representatives this is the actual eta quotient. -/
@[simp] theorem levelSixOrdinaryOrbitEta_mk (z : ℍ) :
    levelSixOrdinaryOrbitEta (Quotient.mk _ z) = levelSixOrdinaryEta z := rfl

private theorem ordinaryEta_T_inv (z : ℍ) : levelSixOrdinaryEta (T⁻¹ • z) = levelSixOrdinaryEta z :=
  levelSixOrdinaryEta_smul _ (by simp) z

private theorem ordinaryEta_normalForm (z : ℍ) (b c : Bool) :
    levelSixOrdinaryEta (levelSixAtkinRepresentative b c z) =
      match b, c with
      | false, false => levelSixOrdinaryEta z
      | true, false => (levelSixOrdinaryEta z - 9) / (levelSixOrdinaryEta z - 1)
      | false, true => 9 / levelSixOrdinaryEta z
      | true, true => 9 * (levelSixOrdinaryEta z - 1) / (levelSixOrdinaryEta z - 9) := by
  cases b <;> cases c
  · simp [levelSixAtkinRepresentative_zero]
  · simpa [levelSixAtkinRepresentative, optionalAtkin, levelSixAtkinPerm_true_apply] using
      levelSixOrdinaryEta_atkinThree z
  · simpa [levelSixAtkinRepresentative_two, levelSixAtkinPerm_false_apply] using
      levelSixOrdinaryEta_atkinTwo z
  · have h := levelSixOrdinaryEta_fricke (T⁻¹ • z)
    rw [ordinaryEta_T_inv] at h
    simpa [levelSixFricke_eq_atkinLehner_comp, mul_smul,
      levelSixAtkinRepresentative, optionalAtkin, Equiv.Perm.mul_apply,
      levelSixAtkinPerm_false_apply, levelSixAtkinPerm_true_apply] using h

open Polynomial in
private noncomputable def atkinFixedPolynomial : ℂ[X] :=
  X * (X - 1) * (X - 9) * (X ^ 2 - 2 * X + 9) * (X ^ 2 - 9) * (X ^ 2 - 18 * X + 9)

private def ordinaryExceptionalValues : Set ℂ := { t | atkinFixedPolynomial.IsRoot t }

private theorem ordinaryExceptionalValues_finite : ordinaryExceptionalValues.Finite := by
  apply Polynomial.finite_setOfPred_isRoot
  intro h
  have h' := congrArg (Polynomial.eval (2 : ℂ)) h
  norm_num [atkinFixedPolynomial] at h'

private theorem atkin_is_identity_of_not_exceptional (z : ℍ) (b c : Bool)
    (h : levelSixOrdinaryEta (levelSixAtkinRepresentative b c z) = levelSixOrdinaryEta z)
    (hex : levelSixOrdinaryEta z ∉ ordinaryExceptionalValues) : b = false ∧ c = false := by
  rw [ordinaryEta_normalForm] at h
  by_contra hn
  apply hex
  change atkinFixedPolynomial.eval (levelSixOrdinaryEta z) = 0
  set t := levelSixOrdinaryEta z
  simp only [atkinFixedPolynomial, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_ofNat]
  by_cases ht0 : t = 0
  · simp [ht0]
  by_cases ht1 : t = 1
  · simp [ht1]
  by_cases ht9 : t = 9
  · simp [ht9]
  cases b <;> cases c
  · exact (hn ⟨rfl, rfl⟩).elim
  · have hp : t ^ 2 - 9 = 0 := by
      have hh := (div_eq_iff ht0).mp h
      linear_combination -hh
    simp [hp]
  · have hp : t ^ 2 - 2 * t + 9 = 0 := by
      have hh := (div_eq_iff (sub_ne_zero.mpr ht1)).mp h
      linear_combination -hh
    simp [hp]
  · have hp : t ^ 2 - 18 * t + 9 = 0 := by
      have hh := (div_eq_iff (sub_ne_zero.mpr ht9)).mp h
      linear_combination -hh
    simp [hp]

private theorem eq_ordinaryOrbit_of_not_exceptional (z w : ℍ)
    (he : levelSixOrdinaryEta z = levelSixOrdinaryEta w)
    (hex : levelSixOrdinaryEta z ∉ ordinaryExceptionalValues) :
    (Quotient.mk _ w : LevelSixOrdinaryOrbit) = Quotient.mk _ z := by
  have hU : levelSixAnalyticU z = levelSixAnalyticU w := by
    simp only [levelSixAnalyticU_eq_ordinaryEta, he]
  have hJ : levelSixAnalyticJ z = levelSixAnalyticJ w := by
    simp only [levelSixAnalyticJ, hU]
  obtain ⟨g, hg⟩ := (levelSixAnalyticJ_eq_iff_projective z w).mp hJ
  obtain ⟨γ, b, c, hγ⟩ := levelSixProjectiveGroup_normalForm g.property
  rw [hγ, Equiv.Perm.mul_apply, levelSixGammaPerm_apply] at hg
  have hmem : (6 : ℤ) ∣ γ.val 1 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (CongruenceSubgroup.Gamma0_mem.mp γ.property)
  have h : levelSixOrdinaryEta (levelSixAtkinRepresentative b c z) = levelSixOrdinaryEta z :=
    (levelSixOrdinaryEta_smul _ hmem _).symm.trans ((congrArg _ hg).trans he.symm)
  obtain ⟨rfl, rfl⟩ := atkin_is_identity_of_not_exceptional z b c h hex
  rw [levelSixAtkinRepresentative_zero, Equiv.Perm.one_apply] at hg
  exact Quotient.sound (show MulAction.orbitRel (CongruenceSubgroup.Gamma0 6) ℍ w z from
    ⟨γ, hg⟩)

private theorem isOpenMap_levelSixOrdinaryEta : IsOpenMap levelSixOrdinaryEta := by
  have hpre : IsPreconnected upperHalfPlaneSet :=
    (convex_halfSpace_im_gt 0).isPreconnected
  have hA : AnalyticOnNhd ℂ (levelSixOrdinaryEta ∘ ofComplex) upperHalfPlaneSet :=
    (UpperHalfPlane.mdifferentiable_iff.mp mdifferentiable_levelSixOrdinaryEta).analyticOnNhd
      isOpen_upperHalfPlaneSet
  have hnot : ¬ ∃ c : ℂ, ∀ w ∈ upperHalfPlaneSet, (levelSixOrdinaryEta ∘ ofComplex) w = c := by
    rintro ⟨c, hc⟩
    have hU (z : ℍ) : levelSixAnalyticU z = c * (c - 9) / (c - 1) := by
      rw [levelSixAnalyticU_eq_ordinaryEta,
        show levelSixOrdinaryEta z = c by simpa using hc (z : ℂ) z.coe_im_pos]
    have hJ : levelSixAnalyticJ = fun _ ↦ c * (c - 9) / (c - 1) + 4 +
        81 / (c * (c - 9) / (c - 1)) := by
      funext z
      rw [levelSixAnalyticJ, hU]
    have h := isOpenMap_levelSixAnalyticJ.isOpen_range
    rw [hJ, Set.range_const] at h
    exact (not_isOpen_singleton _ h)
  have h := (hA.is_constant_or_isOpen hpre).resolve_left hnot
  intro V hV
  have hV' := h (((↑) : ℍ → ℂ) '' V) (by rintro _ ⟨z, _, rfl⟩; exact z.coe_im_pos)
    (isOpenEmbedding_coe.isOpenMap V hV)
  simpa [image_image, Function.comp_def, ofComplex_apply] using hV'

private theorem isOpenMap_levelSixOrdinaryOrbitEta : IsOpenMap levelSixOrdinaryOrbitEta := by
  let := gamma0Six_continuousConstSMul
  let mk : ℍ → LevelSixOrdinaryOrbit := Quotient.mk _
  have hmk : IsOpenQuotientMap mk := MulAction.isOpenQuotientMap_quotientMk
  intro V hV
  have h := isOpenMap_levelSixOrdinaryEta (mk ⁻¹' V) (hV.preimage hmk.continuous)
  have he : levelSixOrdinaryEta '' (mk ⁻¹' V) = levelSixOrdinaryOrbitEta '' V := by
    ext c
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨mk z, hz, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨z, rfl⟩ := hmk.surjective x
      exact ⟨z, hx, rfl⟩
  rwa [he] at h

/-- The actual ordinary eta coordinate separates the genuine ordinary orbits. -/
theorem injective_levelSixOrdinaryOrbitEta : Function.Injective levelSixOrdinaryOrbitEta := by
  let := ordinaryOrbit_t2
  intro x y he
  by_contra hn
  obtain ⟨U, V, hU, hV, hx, hy, hUV⟩ := t2_separation hn
  let W := (levelSixOrdinaryOrbitEta '' U) ∩ (levelSixOrdinaryOrbitEta '' V)
  have hW : IsOpen W := (isOpenMap_levelSixOrdinaryOrbitEta _ hU).inter
    (isOpenMap_levelSixOrdinaryOrbitEta _ hV)
  have hne : W.Nonempty := ⟨_, ⟨x, hx, rfl⟩, ⟨y, hy, he.symm⟩⟩
  obtain ⟨c, ⟨⟨⟨z⟩, hz, hzc⟩, ⟨⟨w⟩, hw, hwc⟩⟩, hc⟩ :=
    (ordinaryExceptionalValues_finite.countable.dense_compl ℝ).inter_open_nonempty _ hW hne
  change levelSixOrdinaryEta z = c at hzc
  change levelSixOrdinaryEta w = c at hwc
  change (⟦z⟧ : LevelSixOrdinaryOrbit) ∈ U at hz
  change (⟦w⟧ : LevelSixOrdinaryOrbit) ∈ V at hw
  have h := eq_ordinaryOrbit_of_not_exceptional z w (hzc.trans hwc.symm) (hzc.symm ▸ hc)
  exact (Set.disjoint_left.mp hUV hz) (h ▸ hw)

/-- Equal values of the ordinary eta coordinate characterize the ordinary group relation. -/
theorem levelSixOrdinaryEta_eq_iff_gamma0 (z w : ℍ) :
    levelSixOrdinaryEta z = levelSixOrdinaryEta w ↔
      ∃ γ : CongruenceSubgroup.Gamma0 6, γ.val • z = w := by
  constructor
  · intro h
    exact Quotient.exact (injective_levelSixOrdinaryOrbitEta
      (show levelSixOrdinaryOrbitEta (Quotient.mk _ w) =
        levelSixOrdinaryOrbitEta (Quotient.mk _ z) from h.symm))
  · rintro ⟨γ, rfl⟩
    exact (levelSixOrdinaryEta_smul _
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (CongruenceSubgroup.Gamma0_mem.mp γ.property))
      _).symm

end NewmanParity
