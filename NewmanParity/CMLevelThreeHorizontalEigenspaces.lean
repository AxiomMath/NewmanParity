import NewmanParity.CMLevelThreeEigenspaces
import NewmanParity.CMLevelThreeModelCompatibility
import NewmanParity.CMLevelThreeHorizontalMarks

/-!
# The two actual horizontal eigenspaces on the same reduced CM curve

The root-one and root-zero eigenspaces are reductions of the two oriented
complex markings. They give the selected eta residue and the reciprocal
eta residue at the neighboring class, respectively. Thus the correspondence
of the two horizontal target invariants with actual kernels also identifies
which kernel is annihilated by each split prime of the specialized CM order.
-/

open IsLocalRing NumberField Polynomial WeierstrassCurve
open scoped PeriodPair

namespace NewmanParity

private abbrev K := AlgebraicClosure ComplexTwoResidue
local notation "A₂" => complexTwoValuationSubring
local notation "ι" => algebraMap ComplexTwoResidue K
private noncomputable abbrev f₂ : ZMod 2 →+* K := ZMod.castHom (dvd_refl 2) K
attribute [local instance] complexTwoResidue_isAlgClosed

open scoped Classical in
private theorem levelThreeSourceFiber_eq_of_mark
    (R : WeierstrassCurve ComplexTwoResidue) [R.IsElliptic] (hj : R.j ≠ 0)
    (S : {H : AddSubgroup R.toAffine.Point // Nat.card H = 3})
    {x y : ComplexTwoResidue} (hn : R.toAffine.Nonsingular x y)
    (ho : addOrderOf (Affine.Point.some x y hn) = 3)
    (hS : S.val = AddSubgroup.zmultiples (Affine.Point.some x y hn)) :
    (levelThreeSubgroupsEquivSourceFiber R hj S : ComplexTwoResidue) =
      levelThreeMarkedCoordinate R x := by
  have he :
      S = ⟨AddSubgroup.zmultiples (Affine.Point.some x y hn), by rw [Nat.card_zmultiples, ho]⟩ :=
    Subtype.ext hS
  rw [he]
  exact levelThreeSubgroupsEquivSourceFiber_apply_zmultiples R hj hn ho

open scoped Classical in
private theorem cmHorizontalSubgroup_target_root_iff {D : ℕ} (hd : 0 < D)
    (hD : D % 24 = 23) (hsq : Squarefree D) (B : ClassGroup (𝓞 (CMField D)))
    (R : WeierstrassCurve ComplexTwoResidue) [R.IsElliptic] (hj : R.j ≠ 0)
    (hB : R.j = cmClassJResidue hD hsq B)
    (U V : {S : AddSubgroup R.toAffine.Point // Nat.card S = 3})
    (hU : ι (levelThreeSubgroupsEquivSourceFiber R hj U).val = cmHorizontalResidue hd hD hsq B)
    (hV : ι (levelThreeSubgroupsEquivSourceFiber R hj V).val =
      (cmHorizontalResidue hd hD hsq
        (B * ClassGroup.mk (CMField D) (cmOrientedFractionalIdeal D hD hsq 3 (by decide) 1)))⁻¹)
    (S : {S : AddSubgroup R.toAffine.Point // Nat.card S = 3}) :
    let t := ι (levelThreeSubgroupsEquivSourceFiber R hj S).val
    (cmHilbertClassPolynomialModTwo D hD hsq).eval₂ f₂ ((t + 1) ^ 4 / t) = 0 ↔
      S.val = U.val ∨ S.val = V.val := by
  let H := cmHilbertClassPolynomialModTwo D hD hsq
  let e := levelThreeSubgroupsEquivSourceFiber R hj
  let t := ι (e S).val
  have ht : t ≠ 0 := (map_ne_zero ι).mpr (e S).property.1
  have hsource : (t + 1) ^ 4 / t ^ 3 = ι (cmClassJResidue hD hsq B) := by
    rw [← hB]
    simpa only [map_div₀, map_pow, map_add, map_one] using congrArg ι (e S).property.2
  have hroot : H.eval₂ f₂ ((t + 1) ^ 4 / t ^ 3) = 0 := by
    rw [hsource, ← eval_map, map_cmHilbertClassPolynomialModTwo_eq_prod hD hsq
      complexTwoAlgClosedResidueMap, eval_prod, Finset.prod_eq_zero_iff]
    refine ⟨B, Finset.mem_univ _, ?_⟩
    simp only [eval_sub, eval_X, eval_C]
    change ι (cmClassJResidue hD hsq B) - ι (cmClassJResidue hD hsq B) = 0
    exact sub_self _
  have hedge := eval₂_edgePolynomial_eq_zero_iff_of_ne_zero f₂ ht
    (monic_cmHilbertClassPolynomialModTwo D hD hsq)
  rw [and_iff_left hroot] at hedge
  change H.eval₂ f₂ ((t + 1) ^ 4 / t) = 0 ↔ _
  rw [← hedge, eval₂_edgePolynomial_cm_root_at_source_iff hd hD hsq B hsource, ← hU, ← hV]
  have heq (T : {S : AddSubgroup R.toAffine.Point // Nat.card S = 3}) :
      t = ι (e T).val ↔ S.val = T.val :=
    ⟨fun h ↦ congrArg Subtype.val (e.injective (Subtype.ext ((ι).injective h))),
      fun h ↦ congrArg (fun x ↦ ι (e x).val) (Subtype.ext h)⟩
  exact or_congr (heq U) (heq V)

open scoped Classical in
/-- The two oriented CM forms give actual marked three-torsion eigenspaces on
one ordinary good model, with the two eta residue coordinates. -/
abbrev CMHorizontalEigenspaces {D : ℕ} (hd : 0 < D) (hD : D % 24 = 23)
    (hsq : Squarefree D) (B : ClassGroup (𝓞 (CMField D))) : Prop :=
    let Q₁ := (cmClassOrientedForm hd hD hsq 1 levelSixOrientation_one B).val.toPositiveCMForm
    let p := ClassGroup.mk (CMField D) (cmOrientedFractionalIdeal D hD hsq 3 (by decide) 1)
    let L₁ := PeriodPair.ofTau (Q₁.point hd)
    ∃ a : integralClosure ℤ ℂ,
      let W := twoReductionModel (complexIntegralToValuationSubring A₂ a)
      let V := W.map (A₂).subtype
      let R := W.map (residue A₂)
      ∃ (hΔ : R.Δ ≠ 0) (_ : R.IsElliptic) (hj : R.j ≠ 0),
        R.j = cmClassJResidue hD hsq B ∧
        ∃ (ρ : CMOrder D ≃+* rationalEndSubring ComplexTwoResidue R)
          (Q₀ : PositiveCMForm D),
          Q₀.idealClass hd hD hsq = B ∧ (3 : ℤ) ∣ Q₀.a ∧ (Q₀.orderConstant : ZMod 3) = 0 ∧
          let L₀ := PeriodPair.ofTau (Q₀.point hd)
          ∃ (γ₁ : VariableChange ℂ) (hγ₁ : γ₁ • L₁.weierstrassCurve = V)
            (γ₀ : VariableChange ℂ) (hγ₀ : γ₀ • L₀.weierstrassCurve = V),
            let β := (ρ QuadraticAlgebra.omega).val
            let P₁ :=
              reduceHom hΔ (levelThreeChangePointAddEquiv γ₁ hγ₁ (cmUniformization L₁ (1 / 3)))
            let P₀ :=
              reduceHom hΔ (levelThreeChangePointAddEquiv γ₀ hγ₀ (cmUniformization L₀ (1 / 3)))
            let S₁ := threeTorsionEigenspace β 1
            let S₀ := threeTorsionEigenspace β 0
            S₁ = AddSubgroup.zmultiples P₁ ∧ S₀ = AddSubgroup.zmultiples P₀ ∧
              S₁ ≠ S₀ ∧
              ∃ (h₁ : Nat.card S₁ = 3) (h₀ : Nat.card S₀ = 3),
                ι (levelThreeSubgroupsEquivSourceFiber R hj ⟨S₁, h₁⟩ : ComplexTwoResidue) =
                  cmHorizontalResidue hd hD hsq B ∧
                ι (levelThreeSubgroupsEquivSourceFiber R hj ⟨S₀, h₀⟩ : ComplexTwoResidue) =
                  (cmHorizontalResidue hd hD hsq (B * p))⁻¹ ∧
                ∀ S : {T : AddSubgroup R.toAffine.Point // Nat.card T = 3},
                  let t := ι (levelThreeSubgroupsEquivSourceFiber R hj S).val
                  (cmHilbertClassPolynomialModTwo D hD hsq).eval₂ f₂ ((t + 1) ^ 4 / t) = 0 ↔
                    S.val = S₁ ∨ S.val = S₀

open scoped Classical in
/-- On one ordinary good model of a classical CM residue, the actual specializations
of the root-one mark and its opposite are the two eigenspaces of `ω` in the full
geometric endomorphism ring. Their distinct coordinates are the chosen eta residue
and its opposite, and they are exactly the subgroups with horizontal quotient target. -/
theorem exists_cmHorizontalEigenspaces {D : ℕ} (hd : 0 < D) (hD : D % 24 = 23)
    (hsq : Squarefree D) (B : ClassGroup (𝓞 (CMField D))) :
    CMHorizontalEigenspaces hd hD hsq B := by
  let Q₁ := (cmClassOrientedForm hd hD hsq 1 levelSixOrientation_one B).val.toPositiveCMForm
  let L₁ := PeriodPair.ofTau (Q₁.point hd)
  have hQ₁cl : Q₁.idealClass hd hD hsq = B :=
    cmClassOrientedForm_idealClass hd hD hsq 1 levelSixOrientation_one B
  have hQ₁ : (3 : ℤ) ∣ Q₁.a := (by decide : (3 : ℤ) ∣ 6).trans
    (cmClassOrientedForm hd hD hsq 1 levelSixOrientation_one B).val.level
  obtain ⟨a, hΔ, hRi, hJ, ha, γ₁, hγ₁, e₁, ρ, he₁, hω⟩ :=
    Q₁.exists_cmOrder_equiv_rationalEndSubring hd hD hsq
  let W := twoReductionModel (complexIntegralToValuationSubring A₂ a)
  let V := W.map (A₂).subtype
  let R := W.map (residue A₂)
  let : R.IsElliptic := hRi
  let : W.IsElliptic := ⟨(residue_ne_zero_iff_isUnit W.Δ).mp (by rwa [← map_Δ])⟩
  let : V.IsElliptic := inferInstanceAs (W.map (A₂).subtype).IsElliptic
  have hJB : R.j = cmClassJResidue hD hsq B := hJ.trans (congrArg _ hQ₁cl)
  have hj : R.j ≠ 0 := hJB.trans_ne (cmClassJResidue_ne_zero hd hD hsq B)
  obtain ⟨Q₀, hQ₀cl, hQ₀, hm₀, hη₀⟩ := exists_cmOppositeHorizontalForm hd hD hsq B
  let L₀ := PeriodPair.ofTau (Q₀.point hd)
  let : L₀.weierstrassCurve.IsElliptic := periodPair_isElliptic L₀
  let : L₁.weierstrassCurve.IsElliptic := periodPair_isElliptic L₁
  have hL₁ : L₁.jLattice = cmClassJ D B := (PeriodPair.jLattice_ofTau _).trans
    ((Q₁.cmClassJ_idealClass hd hD hsq).symm.trans (congrArg _ hQ₁cl))
  have hL₀ : L₀.jLattice = cmClassJ D B := (PeriodPair.jLattice_ofTau _).trans
    ((Q₀.cmClassJ_idealClass hd hD hsq).symm.trans (congrArg _ hQ₀cl))
  have hγj : (γ₁ • L₁.weierstrassCurve).j = V.j := by
    simp only [j_eq]
    rw [hγ₁]
  have hLV : L₁.weierstrassCurve.j = V.j :=
    (variableChange_j L₁.weierstrassCurve γ₁).symm.trans hγj
  have h₀V : L₀.weierstrassCurve.j = V.j := (periodPair_j L₀).trans
    (hL₀.trans (hL₁.symm.trans ((periodPair_j L₁).symm.trans hLV)))
  obtain ⟨γ₀, hγ₀⟩ := exists_variableChange_of_j_eq L₀.weierstrassCurve V h₀V
  let f₁ := levelThreeChangePointAddEquiv γ₁ hγ₁
  let f₀ := levelThreeChangePointAddEquiv γ₀ hγ₀
  let β := (ρ QuadraticAlgebra.omega).val
  let c := cmComplexEmbedding D QuadraticAlgebra.omega
  have he (P : L₁.weierstrassCurve.toAffine.Point) : e₁ P = f₁ P := he₁ P
  have hf₁ (w : ℂ) : β (reduceHom hΔ (f₁ (cmUniformization L₁ w))) =
      reduceHom hΔ (f₁ (cmUniformization L₁ (c * w))) := by
    simpa only [he] using hω w
  have hf₀ := specialized_uniformization_scalar_eq_of_jLattice_eq L₁ L₀
    (hL₁.trans hL₀.symm) c (complexIntegralToValuationSubring A₂ a) ha hΔ γ₁ γ₀ hγ₁ hγ₀
    (ρ QuadraticAlgebra.omega) hf₁
  have hm₁ : (Q₁.orderConstant : ZMod 3) = 1 := cmHorizontalForm_orderConstant_modThree hd hD hsq B
  let P₁ := reduceHom hΔ (f₁ (cmUniformization L₁ (1 / 3)))
  let P₀ := reduceHom hΔ (f₀ (cmUniformization L₀ (1 / 3)))
  let S₁ := threeTorsionEigenspace β 1
  let S₀ := threeTorsionEigenspace β 0
  have hS₁ : S₁ = AddSubgroup.zmultiples P₁ :=
    (threeTorsionEigenspace_eq_of_intCast_eq β (by simpa only [Int.cast_one] using hm₁)).symm.trans
      (Q₁.reduced_threeTorsionEigenspace_eq_zmultiples hd hD hsq hQ₁ W hΔ f₁ β hf₁)
  have hS₀ : S₀ = AddSubgroup.zmultiples P₀ :=
    (threeTorsionEigenspace_eq_of_intCast_eq β (by simpa only [Int.cast_zero] using hm₀)).symm.trans
      (Q₀.reduced_threeTorsionEigenspace_eq_zmultiples hd hD hsq hQ₀ W hΔ f₀ β hf₀)
  obtain ⟨r₁, t₁, hn₁, hP₁, ho₁, hcoord₁⟩ :=
    exists_cmHorizontalMark_reduce_eq_residue hd hD hsq B W hΔ ha γ₁ hγ₁
  obtain ⟨r₀, t₀, _, hn₀, _, hP₀, ho₀, hcoord₀⟩ :=
    exists_levelThreeAnalyticMark_reduce_eq_eta (Q₀.point hd) (Q₀.isIntegral_modularJ hd hD hsq)
      (Q₀.isIntegral_modularJ_scalePoint hd hD hsq 3 (by decide) hQ₀) W hΔ ha γ₀ hγ₀
  have h₁ : Nat.card S₁ = 3 :=
    (congrArg (fun S : AddSubgroup R.toAffine.Point ↦ Nat.card S) hS₁).trans
      ((Nat.card_zmultiples P₁).trans ho₁)
  have h₀ : Nat.card S₀ = 3 :=
    (congrArg (fun S : AddSubgroup R.toAffine.Point ↦ Nat.card S) hS₀).trans
      ((Nat.card_zmultiples P₀).trans ho₀)
  have hmark₁ : ι (levelThreeSubgroupsEquivSourceFiber R hj ⟨S₁, h₁⟩).val =
      cmHorizontalResidue hd hD hsq B := by
    have heq := levelThreeSourceFiber_eq_of_mark R hj ⟨S₁, h₁⟩ hn₁
      (hP₁ ▸ ho₁) (hS₁.trans (congrArg AddSubgroup.zmultiples hP₁))
    exact (congrArg ι heq).trans hcoord₁
  have hmark₀ : ι (levelThreeSubgroupsEquivSourceFiber R hj ⟨S₀, h₀⟩).val =
      (cmHorizontalResidue hd hD hsq
        (B * ClassGroup.mk (CMField D) (cmOrientedFractionalIdeal D hD hsq 3 (by decide) 1)))⁻¹ := by
    have heq := levelThreeSourceFiber_eq_of_mark R hj ⟨S₀, h₀⟩ hn₀
      (hP₀ ▸ ho₀) (hS₀.trans (congrArg AddSubgroup.zmultiples hP₀))
    exact (congrArg ι heq).trans (hcoord₀.trans hη₀)
  have hne : S₁ ≠ S₀ := by
    intro hS
    have heq : (⟨S₁, h₁⟩ : {S : AddSubgroup R.toAffine.Point // Nat.card S = 3}) =
        ⟨S₀, h₀⟩ := Subtype.ext hS
    rw [heq, hmark₀] at hmark₁
    exact cmHorizontalResidue_ne_inv hd hD hsq B _ hmark₁.symm
  exact ⟨a, hΔ, hRi, hj, hJB, ρ, Q₀, hQ₀cl, hQ₀, hm₀, γ₁, hγ₁, γ₀, hγ₀,
    hS₁, hS₀, hne, h₁, h₀, hmark₁, hmark₀,
    cmHorizontalSubgroup_target_root_iff hd hD hsq B R hj hJB
      ⟨S₁, h₁⟩ ⟨S₀, h₀⟩ hmark₁ hmark₀⟩

end NewmanParity
