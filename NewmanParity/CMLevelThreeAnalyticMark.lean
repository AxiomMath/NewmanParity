import NewmanParity.CMHorizontalOrientation
import NewmanParity.LevelThreeAnalyticTateComparison
import NewmanParity.LevelThreeGeometricPullback
import Theorems.Thm_PeriodPair_jLattice_ofTau
import Mathlib.Tactic.LinearCombination

/-!
# The common reduction of the actual analytic level-three marking

The normalized analytic target is defined over the common valuation ring. Its
special fibre is the explicit Tate target of the same reduced mark. The two
invariants therefore identify the eta residue with its marked coordinate.
-/

open IsLocalRing NumberField UpperHalfPlane WeierstrassCurve
open scoped PeriodPair

namespace NewmanParity

local notation "A" => complexTwoValuationSubring
local notation "K" => AlgebraicClosure ComplexTwoResidue
local notation "ρ" => complexTwoAlgClosedResidueMap

private theorem j_congr {R : Type*} [CommRing R] {U V : WeierstrassCurve R}
    [U.IsElliptic] [V.IsElliptic] (h : U = V) : U.j = V.j := by
  subst V
  rfl

private theorem j_residue_eq (W : WeierstrassCurve A) [W.IsElliptic]
    (J : integralClosure ℤ ℂ) (hJ : (W.map (A).subtype).j = (J : ℂ)) :
    (W.map (residue A)).j = complexTwoResidueMap J := by
  have h : W.j = complexIntegralToValuationSubring A J := by
    apply (A).subtype_injective
    rw [← map_j]
    exact hJ
  rw [map_j, h]
  rfl

open scoped Classical in
/-- The common reduction of the geometric mark `1/3` has order three; its
actual abscissa gives the reduced eta coordinate for the very same mark. -/
theorem exists_levelThreeAnalyticMark_reduce_eq_eta (z : ℍ)
    (h₁ : IsIntegral ℤ (modularJ z))
    (h₂ : IsIntegral ℤ (modularJ (scalePoint 3 (by decide) z)))
    (W : WeierstrassCurve A) (hΔ : (W.map (residue A)).Δ ≠ 0) (ha₁ : residue A W.a₁ ≠ 0)
    (γ : VariableChange ℂ) (hγ : γ • (PeriodPair.ofTau z).weierstrassCurve = W.map (A).subtype) :
    let L := PeriodPair.ofTau z
    let V := W.map (A).subtype
    let R := W.map (residue A)
    let p : ℂ := 1 / 3
    let e := levelThreeChangePointAddEquiv γ hγ
    ∃ (r t : A) (hP : V.toAffine.Nonsingular (r : ℂ) (t : ℂ))
        (hP₀ : R.toAffine.Nonsingular (residue A r) (residue A t)),
      e (cmUniformization L p) = .some (r : ℂ) (t : ℂ) hP ∧
      reduceHom hΔ (e (cmUniformization L p)) = .some (residue A r) (residue A t) hP₀ ∧
      addOrderOf (reduceHom hΔ (e (cmUniformization L p))) = 3 ∧
      algebraMap ComplexTwoResidue K (levelThreeMarkedCoordinate R (residue A r)) =
        ρ ⟨levelThreeAnalyticT z, isIntegral_levelThreeAnalyticT h₁⟩ := by
  let L := PeriodPair.ofTau z
  let M := levelThreeQuotientPeriod z
  let V := W.map (A).subtype
  let R := W.map (residue A)
  let p : ℂ := 1 / 3
  let e := levelThreeChangePointAddEquiv γ hγ
  let : W.IsElliptic := ⟨(residue_ne_zero_iff_isUnit W.Δ).mp (by rwa [← map_Δ])⟩
  let : V.IsElliptic := by dsimp only [V]; infer_instance
  let : R.IsElliptic := by dsimp only [R]; infer_instance
  let := periodPair_isElliptic L
  let := periodPair_isElliptic M
  obtain ⟨r, t, b, C, hP, he, _, _, _, hT, hb, hb₁, hcoord⟩ :=
    exists_integral_levelThreeAnalyticTateReduction A z W hΔ ha₁ γ hγ
  let VT := levelThreeIntegralTateTarget b
  let RT := levelThreeTateTarget (residue A b)
  let : RT.IsElliptic := levelThreeTateTarget_isElliptic hb hb₁
  let : VT.IsElliptic := ⟨(residue_ne_zero_iff_isUnit VT.Δ).mp (by
    rw [← map_Δ, map_levelThreeIntegralTateTarget A]
    exact isUnit_iff_ne_zero.mp RT.isUnit_Δ)⟩
  let : (VT.map (A).subtype).IsElliptic := inferInstance
  have hVj : V.j = modularJ z :=
    (j_congr hγ.symm).trans ((variableChange_j L.weierstrassCurve γ).trans
      ((periodPair_j L).trans (PeriodPair.jLattice_ofTau z)))
  have hjR : R.j = complexTwoResidueMap ⟨modularJ z, h₁⟩ :=
    j_residue_eq W ⟨modularJ z, h₁⟩ hVj
  have htj : (VT.map (A).subtype).j = modularJ (scalePoint 3 (by decide) z) :=
    (j_congr hT.symm).trans ((variableChange_j M.weierstrassCurve (C.map (A).subtype * γ)).trans
      (levelThreeQuotientPeriod_j z))
  have hvj : RT.j = complexTwoResidueMap ⟨modularJ (scalePoint 3 (by decide) z), h₂⟩ :=
    (j_congr (map_levelThreeIntegralTateTarget A b).symm).trans
      (j_residue_eq VT ⟨modularJ (scalePoint 3 (by decide) z), h₂⟩ htj)
  let hP₀ := Affine.nonsingular_residue W hΔ hP.1
  have hred : reduceHom hΔ (e (cmUniformization L p)) = .some (residue A r) (residue A t) hP₀ := by
    rw [he]
    change reducePoint hΔ (.some (r : ℂ) (t : ℂ) hP) = _
    rw [reducePoint_some_of_mem hΔ hP r.property]
  have ho : addOrderOf (e (cmUniformization L p)) = 3 := by
    rw [e.addOrderOf_eq]
    exact addOrderOf_cmUniformization_one_third z
  have ho₀ : addOrderOf (reduceHom hΔ (e (cmUniformization L p))) = 3 := by
    rw [he]
    rw [he] at ho
    exact addOrderOf_reduceHom_eq_three A W hΔ hP ho
  let s : ComplexTwoResidue := levelThreeMarkedCoordinate R (residue A r)
  have hs := levelThreeMarkedCoordinate_mem_sourceFiber R
    (isRoot_Ψ₃_of_addOrderOf_eq_three hP₀ (hred ▸ ho₀))
  have hst : (s + 1) ^ 4 / s = RT.j := by
    rw [levelThreeTateTarget_j_eq hb hb₁]
    change s = _ at hcoord
    rw [hcoord]
  let ι := algebraMap ComplexTwoResidue K
  let θ := ρ (⟨levelThreeAnalyticT z, isIntegral_levelThreeAnalyticT h₁⟩ : integralClosure ℤ ℂ)
  obtain ⟨hθ, hθs, hθt⟩ := levelThreeAnalyticResidue_source_target z h₁ h₂
    (isIntegral_levelThreeAnalyticT h₁)
  have hj0 : (ι R.j : K) ≠ 0 := by
    apply (map_ne_zero ι).mpr
    have hc : R.c₄ = R.a₁ ^ 4 := by
      have h2 : (2 : ComplexTwoResidue) = 0 := CharP.cast_eq_zero _ 2
      have h4 : (4 : ComplexTwoResidue) = 0 := by linear_combination 2 * h2
      have h24 : (24 : ComplexTwoResidue) = 0 := by linear_combination 12 * h2
      change R.c₄ = _
      simp [c₄, b₂, b₄, h4, h24, ← pow_mul]
    rw [j_eq, hc]
    exact mul_ne_zero (inv_ne_zero hΔ) (pow_ne_zero _ (pow_ne_zero _ ha₁))
  have hxs : (ι s + 1) ^ 4 / (ι s) ^ 3 = ι R.j := by
    simpa only [map_div₀, map_pow, map_add, map_one] using congrArg ι hs.2
  have hys : (θ + 1) ^ 4 / θ ^ 3 = ι R.j := by
    rw [hjR]
    exact hθs
  let x : {x : K // x ≠ 0 ∧ (x + 1) ^ 4 / x ^ 3 = ι R.j} := ⟨ι s, (map_ne_zero ι).mpr hs.1, hxs⟩
  let y : {x : K // x ≠ 0 ∧ (x + 1) ^ 4 / x ^ 3 = ι R.j} := ⟨θ, hθ, hys⟩
  have hxy := levelThreeTargetInvariant_injective_on_sourceFiber hj0 (a₁ := x) (a₂ := y) (by
    change (ι s + 1) ^ 4 / ι s = (θ + 1) ^ 4 / θ
    rw [hθt]
    change (ι s + 1) ^ 4 / ι s = ι (complexTwoResidueMap ⟨_, h₂⟩)
    rw [← hvj]
    simpa only [map_div₀, map_pow, map_add, map_one] using congrArg ι hst)
  exact ⟨r, t, hP, hP₀, he, hred, ho₀, congrArg Subtype.val hxy⟩

open scoped Classical in
/-- For the selected root-one CM orientation, the actual specialization of
`1/3` has the archived horizontal coordinate of its ideal class. -/
theorem exists_cmHorizontalMark_reduce_eq_residue {D : ℕ} (hd : 0 < D)
    (hD : D % 24 = 23) (hsq : Squarefree D) (B : ClassGroup (𝓞 (CMField D)))
    (W : WeierstrassCurve A) (hΔ : (W.map (residue A)).Δ ≠ 0) (ha₁ : residue A W.a₁ ≠ 0)
    (γ : VariableChange ℂ)
    (hγ : γ • (PeriodPair.ofTau
      ((cmClassOrientedForm hd hD hsq 1 levelSixOrientation_one B).val.point hd)).weierstrassCurve =
        W.map (A).subtype) :
    let Q := cmClassOrientedForm hd hD hsq 1 levelSixOrientation_one B
    let L := PeriodPair.ofTau (Q.val.point hd)
    let R := W.map (residue A)
    let P₀ := reduceHom hΔ (levelThreeChangePointAddEquiv γ hγ (cmUniformization L (1 / 3)))
    ∃ (r t : A) (hP₀ : R.toAffine.Nonsingular (residue A r) (residue A t)),
      P₀ = .some (residue A r) (residue A t) hP₀ ∧ addOrderOf P₀ = 3 ∧
      algebraMap ComplexTwoResidue K (levelThreeMarkedCoordinate R (residue A r)) =
        cmHorizontalResidue hd hD hsq B := by
  let Q := cmClassOrientedForm hd hD hsq 1 levelSixOrientation_one B
  let z := Q.val.point hd
  have h₁ := Q.val.toPositiveCMForm.isIntegral_modularJ hd hD hsq
  have h₃ : (3 : ℤ) ∣ Q.val.toPositiveCMForm.a := (by decide : (3 : ℤ) ∣ 6).trans Q.val.level
  have h₂ := Q.val.toPositiveCMForm.isIntegral_modularJ_scalePoint hd hD hsq 3 (by decide) h₃
  obtain ⟨r, t, hP, hP₀, he, hred, horder, heta⟩ :=
    exists_levelThreeAnalyticMark_reduce_eq_eta z h₁ h₂ W hΔ ha₁ γ hγ
  have hcl := cmClassOrientedForm_idealClass hd hD hsq 1 levelSixOrientation_one B
  have hT := cmOrientedClassT_eq_of_idealClass hd hD hsq 1 levelSixOrientation_one Q
  change Q.val.toPositiveCMForm.idealClass hd hD hsq = B at hcl
  rw [hcl] at hT
  have hres : ρ ⟨levelThreeAnalyticT z, isIntegral_levelThreeAnalyticT h₁⟩ =
      cmHorizontalResidue hd hD hsq B :=
    congrArg ρ (Subtype.ext hT.symm)
  exact ⟨r, t, hP₀, hred, horder, heta.trans hres⟩

end NewmanParity
