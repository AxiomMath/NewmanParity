import NewmanParity.LevelThreeSpecializedDual
import NewmanParity.CMLevelThreeAnalyticMark
import Mathlib.Tactic.ReduceModChar

/-!
# The Fricke mark on the very same target model

Multiplication by `τ` takes the Fricke lattice to the enlarged lattice.
The scaling law of the Weierstrass functions identifies this homothety with a
specific Weierstrass coordinate change on the already selected target model.
-/

open IsLocalRing UpperHalfPlane WeierstrassCurve Complex
open scoped PeriodPair
open P2MW.S_PeriodPair_discriminant_ne_zero.PeriodPair
open P2MW.S_PeriodPair_exists_mem_rationalHomSet_forall_apply_toPoint_eq_toPoint_mul.PeriodPair.MulToRat

namespace NewmanParity

private theorem fricke_scale_lattice_eq (z : ℍ) :
    ((PeriodPair.ofTau (levelThreeFricke z)).scale (Units.mk0 (z : ℂ) z.ne_zero)).lattice =
      (levelThreeQuotientPeriod z).lattice := by
  let N := PeriodPair.ofTau (levelThreeFricke z)
  let u := Units.mk0 (z : ℂ) z.ne_zero
  change (N.scale u).lattice = _
  ext w
  rw [mem_scale_lattice_iff]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact (mul_mem_levelThreeQuotientPeriod_iff_levelThreeFricke z v).mpr hv
  · intro hw
    let v : ℂ := (z : ℂ)⁻¹ * w
    have hv : (z : ℂ) * v = w := mul_inv_cancel_left₀ z.ne_zero w
    exact ⟨v, (mul_mem_levelThreeQuotientPeriod_iff_levelThreeFricke z v).mp (hv ▸ hw), hv.symm⟩

private theorem weierstrassCurve_eq_of_same_lattice {L M : PeriodPair} (h : L.lattice = M.lattice) :
    L.weierstrassCurve = M.weierstrassCurve := by
  apply WeierstrassCurve.ext
  · simp
  · simp
  · simp
  · rw [PeriodPair.weierstrassCurve_a₄, PeriodPair.weierstrassCurve_a₄,
      g₂_eq_of_lattice_eq h]
  · rw [PeriodPair.weierstrassCurve_a₆, PeriodPair.weierstrassCurve_a₆,
      g₃_eq_of_lattice_eq h]

private theorem weierstrassP_eq_of_same_lattice {L M : PeriodPair} (h : L.lattice = M.lattice) (w : ℂ) :
    ℘[L] w = ℘[M] w := by
  unfold PeriodPair.weierstrassP
  rw [h]

private theorem derivWeierstrassP_eq_of_same_lattice
    {L M : PeriodPair} (h : L.lattice = M.lattice) (w : ℂ) :
    ℘'[L] w = ℘'[M] w := by
  unfold PeriodPair.derivWeierstrassP
  rw [h]

private theorem scale_weierstrassCurve (L : PeriodPair) (u : ℂˣ) :
    (⟨u, 0, 0, 0⟩ : VariableChange ℂ) • L.weierstrassCurve = (L.scale u).weierstrassCurve := by
  apply WeierstrassCurve.ext
  · simp [variableChange_a₁]
  · simp [variableChange_a₂]
  · simp [variableChange_a₃]
  · rw [PeriodPair.weierstrassCurve_a₄, variableChange_a₄, g₂_scale]
    simp [Units.val_inv_eq_inv_val, inv_pow, div_eq_mul_inv, mul_assoc]
  · rw [PeriodPair.weierstrassCurve_a₆, variableChange_a₆, g₃_scale]
    simp [Units.val_inv_eq_inv_val, inv_pow, div_eq_mul_inv, mul_assoc]

open scoped Classical in
private theorem changeUniformization_finite_coords (L : PeriodPair) (C : VariableChange ℂ)
    {V : WeierstrassCurve ℂ} (h : C • L.weierstrassCurve = V) {w : ℂ} (hw : w ∉ L.lattice) :
    ∃ hP, levelThreeChangePointAddEquiv C h (cmUniformization L w) =
      .some (Affine.vcXInv C (℘[L] w)) (Affine.vcYInv C (℘[L] w) (℘'[L] w / 2)) hP := by
  change ∃ hP, levelThreeChangePointAddEquiv C h (L.toPoint L.discriminant_ne_zero w) = _
  rw [L.toPoint_of_notMem L.discriminant_ne_zero hw]
  subst V
  exact ⟨_, rfl⟩

open scoped Classical in
/-- On the specific model already fixed for the analytic target, the Fricke
change gives precisely the same geometric points as multiplication by `τ`.
In particular the Fricke `1/3` mark is exactly the `τ/3` point on that model. -/
theorem exists_levelThreeFricke_model_change (z : ℍ) (C : VariableChange ℂ)
    {V : WeierstrassCurve ℂ} (hV : C • (levelThreeQuotientPeriod z).weierstrassCurve = V) :
    let N := PeriodPair.ofTau (levelThreeFricke z)
    ∃ (Γ : VariableChange ℂ) (hΓ : Γ • N.weierstrassCurve = V),
      ∀ w, levelThreeChangePointAddEquiv Γ hΓ (cmUniformization N w) =
        levelThreeChangePointAddEquiv C hV (cmUniformization (levelThreeQuotientPeriod z)
          ((z : ℂ) * w)) := by
  let N := PeriodPair.ofTau (levelThreeFricke z)
  let M := levelThreeQuotientPeriod z
  let u := Units.mk0 (z : ℂ) z.ne_zero
  let δ : VariableChange ℂ := ⟨u, 0, 0, 0⟩
  let Γ := C * δ
  have hs : (N.scale u).lattice = M.lattice := fricke_scale_lattice_eq z
  have hδ : δ • N.weierstrassCurve = M.weierstrassCurve :=
    (scale_weierstrassCurve N u).trans (weierstrassCurve_eq_of_same_lattice hs)
  have hΓ : Γ • N.weierstrassCurve = V := by rw [show Γ = C * δ from rfl, mul_smul, hδ, hV]
  refine ⟨Γ, hΓ, fun w ↦ ?_⟩
  by_cases hw : w ∈ N.lattice
  · have hm := (mul_mem_levelThreeQuotientPeriod_iff_levelThreeFricke z w).mpr hw
    rw [(cmUniformization_eq_zero_iff N w).mpr hw, (cmUniformization_eq_zero_iff M _).mpr hm,
      map_zero, map_zero]
  · have hm := mt (mul_mem_levelThreeQuotientPeriod_iff_levelThreeFricke z w).mp hw
    change (u : ℂ) * w ∉ M.lattice at hm
    obtain ⟨h₁, hP⟩ := changeUniformization_finite_coords N Γ hΓ hw
    obtain ⟨h₂, hQ⟩ := changeUniformization_finite_coords M C hV hm
    change levelThreeChangePointAddEquiv Γ hΓ (cmUniformization N w) =
      levelThreeChangePointAddEquiv C hV (cmUniformization M ((u : ℂ) * w))
    rw [hP, hQ, Affine.Point.some.injEq]
    have hx : ℘[M] ((u : ℂ) * w) = (u : ℂ)⁻¹ ^ 2 * ℘[N] w := by
      rw [← weierstrassP_eq_of_same_lattice hs, weierstrassP_scale,
        inv_mul_cancel_left₀ u.ne_zero]
    have hy : ℘'[M] ((u : ℂ) * w) = (u : ℂ)⁻¹ ^ 3 * ℘'[N] w := by
      rw [← derivWeierstrassP_eq_of_same_lattice hs, derivWeierstrassP_scale,
        inv_mul_cancel_left₀ u.ne_zero]
    rw [hx, hy]
    constructor
    · simp only [Affine.vcXInv, Γ, VariableChange.mul_def, δ, mul_zero, zero_add,
        add_zero, mul_one, Units.val_inv_eq_inv_val, Units.val_mul, mul_inv]
      field_simp [u.ne_zero]
      <;> ring
    · simp only [Affine.vcYInv, Γ, VariableChange.mul_def, δ, mul_zero, zero_add,
        add_zero, mul_one, Units.val_inv_eq_inv_val, Units.val_mul, mul_inv]
      field_simp [u.ne_zero]
      <;> ring

local notation "A" => complexTwoValuationSubring
local notation "K" => AlgebraicClosure ComplexTwoResidue
local notation "ρ" => complexTwoAlgClosedResidueMap

/-- The actual Fricke eta coordinates reduce to reciprocals at the fixed
place above two: the numerator `3⁶` reduces to one. -/
theorem levelThreeFricke_eta_residue_eq_inv (z : ℍ)
    (h : IsIntegral ℤ (levelThreeAnalyticT z))
    (hF : IsIntegral ℤ (levelThreeAnalyticT (levelThreeFricke z))) :
    ρ ⟨levelThreeAnalyticT (levelThreeFricke z), hF⟩ =
      (ρ ⟨levelThreeAnalyticT z, h⟩)⁻¹ := by
  let t : integralClosure ℤ ℂ := ⟨levelThreeAnalyticT z, h⟩
  let v : integralClosure ℤ ℂ := ⟨levelThreeAnalyticT (levelThreeFricke z), hF⟩
  have hprod : v * t = 729 := by
    apply Subtype.ext
    change levelThreeAnalyticT (levelThreeFricke z) * levelThreeAnalyticT z =
      (integralClosure ℤ ℂ).val (729 : integralClosure ℤ ℂ)
    rw [levelThreeAnalyticT_fricke, div_mul_cancel₀ _ (levelThreeAnalyticT_ne_zero z), map_ofNat]
    norm_num
  have h729 : (729 : K) = 1 := by
    rw [show (729 : K) = 364 * 2 + 1 by ring, CharP.ofNat_eq_zero K 2, mul_zero, zero_add]
  apply eq_inv_of_mul_eq_one_left
  simpa only [map_mul, map_ofNat, h729] using congrArg ρ hprod

set_option maxHeartbeats 800000 in
open scoped Classical in
/-- The exact rational dual of the normalized Tate quotient is generated on
the target by the reduction of the same Fricke mark. Its marked coordinate
is the inverse of the original analytic eta residue, and both composites
with the literal Tate point map are multiplication by three. -/
theorem exists_levelThreeSpecializedFrickeDual (z : ℍ)
    (h₁ : IsIntegral ℤ (modularJ z))
    (h₂ : IsIntegral ℤ (modularJ (scalePoint 3 (by decide) z)))
    (b : A) (C : VariableChange ℂ) (hb : residue A b ≠ 0) (hb₁ : residue A b + 1 ≠ 0)
    (hr : C.r = ℘[PeriodPair.ofTau z] ((1 : ℂ) / 3))
    (ht : C.t = ℘'[PeriodPair.ofTau z] ((1 : ℂ) / 3) / 2)
    (hU : C • (PeriodPair.ofTau z).weierstrassCurve =
      (levelThreeIntegralTateSource b).map (A).subtype)
    (hV : C • (levelThreeQuotientPeriod z).weierstrassCurve =
      (levelThreeIntegralTateTarget b).map (A).subtype)
    (hS : ((levelThreeIntegralTateSource b).map (residue A)).Δ ≠ 0)
    (hT : ((levelThreeIntegralTateTarget b).map (residue A)).Δ ≠ 0) :
    let S := levelThreeIntegralTateSource b
    let T := levelThreeIntegralTateTarget b
    let q := levelThreeIntegralTateSpecialFiberHom A b hb hb₁
    let e := levelThreeChangePointAddEquiv C hU
    let f := levelThreeChangePointAddEquiv C hV
    let P₀ := reduceHom hT (f (cmUniformization (levelThreeQuotientPeriod z) ((z : ℂ) / 3)))
    ∃ (ψ : (T.map (A).subtype).toAffine.Point →+ (S.map (A).subtype).toAffine.Point)
        (g : (T.map (residue A)).toAffine.Point →+ (S.map (residue A)).toAffine.Point)
        (r t : A) (hP : (T.map (residue A)).toAffine.Nonsingular (residue A r) (residue A t)),
      ψ ∈ rationalHomSet ℂ (T.map (A).subtype) (S.map (A).subtype) ∧
      g ∈ rationalHomSet ComplexTwoResidue (T.map (residue A)) (S.map (residue A)) ∧
      (∀ w, ψ (f (cmUniformization (levelThreeQuotientPeriod z) w)) =
        e (cmUniformization (PeriodPair.ofTau z) (3 * w))) ∧
      (∀ Q, reduceHom hS (ψ Q) = g (reduceHom hT Q)) ∧
      (∀ P, g (q P) = (3 : ℕ) • P) ∧ (∀ Q, q (g Q) = (3 : ℕ) • Q) ∧
      g.ker = AddSubgroup.zmultiples P₀ ∧ P₀ = .some (residue A r) (residue A t) hP ∧
      addOrderOf P₀ = 3 ∧
      algebraMap ComplexTwoResidue K (levelThreeMarkedCoordinate (T.map (residue A)) (residue A r)) =
        (ρ ⟨levelThreeAnalyticT z, isIntegral_levelThreeAnalyticT h₁⟩)⁻¹ := by
  let T := levelThreeIntegralTateTarget b
  let f := levelThreeChangePointAddEquiv C hV
  let M := levelThreeQuotientPeriod z
  let ζ := levelThreeFricke z
  let N := PeriodPair.ofTau ζ
  have hζ₁ : IsIntegral ℤ (modularJ ζ) := by
    change IsIntegral ℤ (modularJ (levelThreeFricke z))
    rwa [levelThreeFricke, modularJ_smul]
  have hζ₂ : IsIntegral ℤ (modularJ (scalePoint 3 (by decide) ζ)) := by
    have hj := congrArg modularJ (scalePoint_levelThreeFricke z)
    rw [modularJ_smul] at hj
    exact hj.symm ▸ h₁
  obtain ⟨Γ, hΓ, hmatch⟩ := exists_levelThreeFricke_model_change z C hV
  have hmatch' : levelThreeChangePointAddEquiv Γ hΓ (cmUniformization N (1 / 3)) =
      f (cmUniformization M ((z : ℂ) / 3)) := by
    rw [hmatch, mul_one_div]
  have ha₁ : residue A T.a₁ ≠ 0 := by simp [T, levelThreeIntegralTateTarget]
  obtain ⟨r, t, _, hP, _, hred, hord, hcoord⟩ :=
    exists_levelThreeAnalyticMark_reduce_eq_eta ζ hζ₁ hζ₂ T hT ha₁ Γ hΓ
  rw [hmatch'] at hred hord
  obtain ⟨_, ψ, g, _, hψ, hg, _, hG, _, hg', hgf, hfg, hk⟩ :=
    exists_levelThreeSpecializedTateDual A z b C hb hb₁ hr ht hU hV hS hT
  have h := levelThreeFricke_eta_residue_eq_inv z (isIntegral_levelThreeAnalyticT h₁)
    (isIntegral_levelThreeAnalyticT hζ₁)
  exact ⟨ψ, g, r, t, hP, hψ, hg, hG, hg', hgf, hfg, hk, hred, hord, hcoord.trans h⟩

end NewmanParity
