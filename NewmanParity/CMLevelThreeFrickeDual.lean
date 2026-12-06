import NewmanParity.LevelThreeFrickeModel
import NewmanParity.CMEndomorphismMaximality

/-!
# The specialized Fricke dual of an actual CM marking

An integral change of variables centered at the actual `1/3` point puts an
ordinary good model in Tate form. On these same integral source and target
models the specialized dual has both multiplication-by-three composites and
the reciprocal eta coordinate of the actual reversed mark.
-/

open IsLocalRing NumberField UpperHalfPlane WeierstrassCurve
open scoped PeriodPair

namespace NewmanParity

local notation "A" => complexTwoValuationSubring
local notation "K" => AlgebraicClosure ComplexTwoResidue
local notation "ρ" => complexTwoAlgClosedResidueMap

open scoped Classical in
/-- A good ordinary source model together with its normalized marked Tate
quotient and the specialization of the analytic Fricke dual. The parameter
`η` is the residue coordinate of the original direction. -/
abbrev LevelThreeGoodFrickeDual (z : ℍ) (W : WeierstrassCurve A)
    (hΔ : (W.map (residue A)).Δ ≠ 0) (γ : VariableChange ℂ)
    (hγ : γ • (PeriodPair.ofTau z).weierstrassCurve = W.map (A).subtype) (η : K) : Prop :=
    let L := PeriodPair.ofTau z
    let M := levelThreeQuotientPeriod z
    let R := W.map (residue A)
    let P := levelThreeChangePointAddEquiv γ hγ (cmUniformization L (1 / 3))
    ∃ (r t b : A) (C : VariableChange A)
        (hP : (W.map (A).subtype).toAffine.Nonsingular (r : ℂ) (t : ℂ))
        (hP₀ : R.toAffine.Nonsingular (residue A r) (residue A t)),
      P = .some (r : ℂ) (t : ℂ) hP ∧
      reduceHom hΔ P = .some (residue A r) (residue A t) hP₀ ∧
      addOrderOf (reduceHom hΔ P) = 3 ∧
      algebraMap ComplexTwoResidue K (levelThreeMarkedCoordinate R (residue A r)) = η ∧
      C.r = r ∧ C.t = t ∧
      let S := levelThreeIntegralTateSource b
      let T := levelThreeIntegralTateTarget b
      let δ := C.map (A).subtype * γ
      C • W = S ∧
      ∃ (hS : (S.map (residue A)).Δ ≠ 0) (hT : (T.map (residue A)).Δ ≠ 0)
          (hU : δ • L.weierstrassCurve = S.map (A).subtype)
          (hV : δ • M.weierstrassCurve = T.map (A).subtype)
          (hb : residue A b ≠ 0) (hb₁ : residue A b + 1 ≠ 0),
        let e := levelThreeChangePointAddEquiv δ hU
        let f := levelThreeChangePointAddEquiv δ hV
        let q := levelThreeIntegralTateSpecialFiberHom A b hb hb₁
        let Q := reduceHom hT (f (cmUniformization M ((z : ℂ) / 3)))
        ∃ (ψ : (T.map (A).subtype).toAffine.Point →+ (S.map (A).subtype).toAffine.Point)
            (g : (T.map (residue A)).toAffine.Point →+ (S.map (residue A)).toAffine.Point)
            (x y : A)
            (hQ : (T.map (residue A)).toAffine.Nonsingular (residue A x) (residue A y)),
          ψ ∈ rationalHomSet ℂ (T.map (A).subtype) (S.map (A).subtype) ∧
          g ∈ rationalHomSet ComplexTwoResidue (T.map (residue A)) (S.map (residue A)) ∧
          (∀ w, ψ (f (cmUniformization M w)) = e (cmUniformization L (3 * w))) ∧
          (∀ U, reduceHom hS (ψ U) = g (reduceHom hT U)) ∧
          (∀ U, g (q U) = (3 : ℕ) • U) ∧ (∀ U, q (g U) = (3 : ℕ) • U) ∧
          g.ker = AddSubgroup.zmultiples Q ∧
          Q = .some (residue A x) (residue A y) hQ ∧ addOrderOf Q = 3 ∧
          algebraMap ComplexTwoResidue K
            (levelThreeMarkedCoordinate (T.map (residue A)) (residue A x)) = η⁻¹

open scoped Classical in
/-- The specialized dual is obtained on the actual integral normalization
centered at the generic analytic mark. Only ordinary good reduction and the
integrality of the two endpoint invariants are needed. -/
theorem exists_levelThreeGoodFrickeDual (z : ℍ)
    (h₁ : IsIntegral ℤ (modularJ z))
    (h₂ : IsIntegral ℤ (modularJ (scalePoint 3 (by decide) z)))
    (W : WeierstrassCurve A) (hΔ : (W.map (residue A)).Δ ≠ 0) (ha₁ : residue A W.a₁ ≠ 0)
    (γ : VariableChange ℂ) (hγ : γ • (PeriodPair.ofTau z).weierstrassCurve = W.map (A).subtype) :
    LevelThreeGoodFrickeDual z W hΔ γ hγ
      (ρ ⟨levelThreeAnalyticT z, isIntegral_levelThreeAnalyticT h₁⟩) := by
  obtain ⟨r, t, b, C, hP, he, hr, ht, hC, hV, hb, hb₁, _⟩ :=
    exists_integral_levelThreeAnalyticTateReduction A z W hΔ ha₁ γ hγ
  let L := PeriodPair.ofTau z
  let δ := C.map (A).subtype * γ
  let S := levelThreeIntegralTateSource b
  let T := levelThreeIntegralTateTarget b
  have hU : δ • L.weierstrassCurve = S.map (A).subtype := by
    rw [show δ = C.map (A).subtype * γ from rfl, mul_smul, hγ, map_variableChange, hC]
  have hS : (S.map (residue A)).Δ ≠ 0 := by
    rw [map_levelThreeIntegralTateSource A]
    let := levelThreeTateCurve_isElliptic hb hb₁
    exact isUnit_iff_ne_zero.mp (levelThreeTateCurve (residue A b)).isUnit_Δ
  have hT : (T.map (residue A)).Δ ≠ 0 := by
    rw [map_levelThreeIntegralTateTarget A]
    let := levelThreeTateTarget_isElliptic hb hb₁
    exact isUnit_iff_ne_zero.mp (levelThreeTateTarget (residue A b)).isUnit_Δ
  obtain ⟨hP', he'⟩ : ∃ hP' : (W.map (A).subtype).toAffine.Nonsingular
      (C.r : ℂ) (C.t : ℂ),
      levelThreeChangePointAddEquiv γ hγ (cmUniformization L (1 / 3)) =
        .some (C.r : ℂ) (C.t : ℂ) hP' := by
    rw [hr, ht]
    exact ⟨hP, he⟩
  obtain ⟨hr', ht'⟩ := levelThree_compositeChange_mark_coordinates A z W C γ hγ hP' he'
  let hP₀ := Affine.nonsingular_residue W hΔ hP.1
  have hred : reduceHom hΔ (levelThreeChangePointAddEquiv γ hγ (cmUniformization L (1 / 3))) =
      .some (residue A r) (residue A t) hP₀ := by
    rw [he]
    change reducePoint hΔ (.some (r : ℂ) (t : ℂ) hP) = _
    rw [reducePoint_some_of_mem hΔ hP r.property]
  have ho : addOrderOf (levelThreeChangePointAddEquiv γ hγ (cmUniformization L (1 / 3))) = 3 := by
    rw [(levelThreeChangePointAddEquiv γ hγ).addOrderOf_eq]
    exact addOrderOf_cmUniformization_one_third z
  have ho₀ : addOrderOf (reduceHom hΔ
      (levelThreeChangePointAddEquiv γ hγ (cmUniformization L (1 / 3)))) = 3 := by
    rw [he] at ho ⊢
    exact addOrderOf_reduceHom_eq_three A W hΔ hP ho
  obtain ⟨x, y, _, hX, _, hx, _, hη⟩ :=
    exists_levelThreeAnalyticMark_reduce_eq_eta z h₁ h₂ W hΔ ha₁ γ hγ
  have hcoord := hred.symm.trans hx
  rw [Affine.Point.some.injEq] at hcoord
  rw [← hcoord.1] at hη
  exact ⟨r, t, b, C, hP, hP₀, he, hred, ho₀, hη, hr, ht, hC, hS, hT, hU, hV, hb, hb₁,
    exists_levelThreeSpecializedFrickeDual z h₁ h₂ b δ hb hb₁ hr' ht' hU hV hS hT⟩

open scoped Classical in
/-- On any ordinary good model of the selected oriented CM form, the literal
Tate quotient and its specialized Fricke dual have the selected residue
coordinate and its reciprocal. -/
theorem exists_cmHorizontal_specializedFrickeDual_on_model {D : ℕ}
    (hd : 0 < D) (hD : D % 24 = 23) (hsq : Squarefree D)
    (B : ClassGroup (𝓞 (CMField D)))
    (W : WeierstrassCurve A) (hΔ : (W.map (residue A)).Δ ≠ 0) (ha₁ : residue A W.a₁ ≠ 0)
    (γ : VariableChange ℂ)
    (hγ : γ • (PeriodPair.ofTau
      ((cmClassOrientedForm hd hD hsq 1 levelSixOrientation_one B).val.point hd)).weierstrassCurve =
        W.map (A).subtype) :
    LevelThreeGoodFrickeDual
      ((cmClassOrientedForm hd hD hsq 1 levelSixOrientation_one B).val.point hd)
      W hΔ γ hγ (cmHorizontalResidue hd hD hsq B) := by
  let Q := cmClassOrientedForm hd hD hsq 1 levelSixOrientation_one B
  let z := Q.val.point hd
  have h₁ := Q.val.toPositiveCMForm.isIntegral_modularJ hd hD hsq
  have h₃ : (3 : ℤ) ∣ Q.val.toPositiveCMForm.a := (by decide : (3 : ℤ) ∣ 6).trans Q.val.level
  have h₂ := Q.val.toPositiveCMForm.isIntegral_modularJ_scalePoint hd hD hsq 3 (by decide) h₃
  have hcl := cmClassOrientedForm_idealClass hd hD hsq 1 levelSixOrientation_one B
  have hT := cmOrientedClassT_eq_of_idealClass hd hD hsq 1 levelSixOrientation_one Q
  change Q.val.toPositiveCMForm.idealClass hd hD hsq = B at hcl
  rw [hcl] at hT
  have hres : ρ ⟨levelThreeAnalyticT z, isIntegral_levelThreeAnalyticT h₁⟩ =
      cmHorizontalResidue hd hD hsq B := congrArg ρ (Subtype.ext hT.symm)
  rw [← hres]
  exact exists_levelThreeGoodFrickeDual z h₁ h₂ W hΔ ha₁ γ hγ

open scoped Classical in
/-- At the common place above two, the selected horizontal mark of each ideal
class yields the literal Tate quotient on its actual ordinary CM good model,
with the specialized reverse kernel generated by the Fricke mark and reverse
coordinate equal to the reciprocal of the selected eta residue. -/
theorem exists_cmHorizontal_specializedFrickeDual {D : ℕ}
    (hd : 0 < D) (hD : D % 24 = 23) (hsq : Squarefree D)
    (B : ClassGroup (𝓞 (CMField D))) :
    let Q := (cmClassOrientedForm hd hD hsq 1 levelSixOrientation_one B).val.toPositiveCMForm
    let z := Q.point hd
    ∃ a : integralClosure ℤ ℂ,
      let W := twoReductionModel (complexIntegralToValuationSubring A a)
      let R := W.map (residue A)
      ∃ (hΔ : R.Δ ≠ 0) (_ : R.IsElliptic) (γ : VariableChange ℂ)
          (hγ : γ • (PeriodPair.ofTau z).weierstrassCurve = W.map (A).subtype),
        R.j = cmClassJResidue hD hsq B ∧
        LevelThreeGoodFrickeDual z W hΔ γ hγ (cmHorizontalResidue hd hD hsq B) := by
  let Q := cmClassOrientedForm hd hD hsq 1 levelSixOrientation_one B
  have hcl := cmClassOrientedForm_idealClass hd hD hsq 1 levelSixOrientation_one B
  obtain ⟨a, hΔ, hRi, hJ, ha, γ, hγ, _, _, _, _⟩ :=
    Q.val.toPositiveCMForm.exists_cmOrder_equiv_rationalEndSubring hd hD hsq
  refine ⟨a, hΔ, hRi, γ, hγ, hJ.trans (congrArg _ hcl), ?_⟩
  exact exists_cmHorizontal_specializedFrickeDual_on_model hd hD hsq B _ hΔ ha γ hγ

end NewmanParity
