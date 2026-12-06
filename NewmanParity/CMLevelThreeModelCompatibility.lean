import NewmanParity.CMEndomorphismMaximality
import NewmanParity.LevelThreeAnalyticTateComparison

/-!
# Comparing different CM form presentations on one residue model

Equal classical invariants give homothetic lattices. The homothety commutes
with the analytic order action. After transport to a common ordinary model,
its reduction is an automorphism and commutes with every reduced rational
endomorphism. Thus both form presentations give the same residual action of
`ω`; equality of their classical invariants alone is not used as this claim.
-/

open IsLocalRing WeierstrassCurve
open scoped PeriodPair

namespace NewmanParity

private theorem exists_rational_homothety (L M : PeriodPair) (h : L.jLattice = M.jLattice) :
    ∃ (u : ℂˣ) (e : L.weierstrassCurve.toAffine.Point ≃+ M.weierstrassCurve.toAffine.Point),
      e.toAddMonoidHom ∈ rationalHomSet ℂ L.weierstrassCurve M.weierstrassCurve ∧
      e.symm.toAddMonoidHom ∈ rationalHomSet ℂ M.weierstrassCurve L.weierstrassCurve ∧
      ∀ w : ℂ, e (cmUniformization L w) = cmUniformization M ((u : ℂ) * w) := by
  obtain ⟨u, hu⟩ := exists_scale_lattice_eq_of_jLattice_eq L M h
  have hl (w : ℂ) (hw : w ∈ L.lattice) : (u : ℂ) * w ∈ M.lattice := by
    rw [← hu, mem_periodPair_scale_iff]
    exact ⟨w, hw, rfl⟩
  have hm (w : ℂ) (hw : w ∈ M.lattice) : ((u⁻¹ : ℂˣ) : ℂ) * w ∈ L.lattice := by
    rw [← hu, mem_periodPair_scale_iff] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    simpa only [← mul_assoc, Units.val_inv_eq_inv_val, inv_mul_cancel₀ u.ne_zero, one_mul] using hv
  obtain ⟨f, hf, hfu⟩ := L.exists_mem_rationalHomSet_forall_apply_toPoint_eq_toPoint_mul M
    L.discriminant_ne_zero M.discriminant_ne_zero (u : ℂ) hl
  obtain ⟨g, hg, hgu⟩ := M.exists_mem_rationalHomSet_forall_apply_toPoint_eq_toPoint_mul L
    M.discriminant_ne_zero L.discriminant_ne_zero ((u⁻¹ : ℂˣ) : ℂ) hm
  have hfu' (w : ℂ) : f (cmUniformization L w) = cmUniformization M ((u : ℂ) * w) := hfu w
  have hgu' (w : ℂ) : g (cmUniformization M w) = cmUniformization L (((u⁻¹ : ℂˣ) : ℂ) * w) := hgu w
  let e : L.weierstrassCurve.toAffine.Point ≃+ M.weierstrassCurve.toAffine.Point := {
    toFun := f
    invFun := g
    left_inv P := by
      obtain ⟨w, rfl⟩ := cmUniformization_surjective L P
      rw [hfu', hgu', ← mul_assoc, Units.val_inv_eq_inv_val, inv_mul_cancel₀ u.ne_zero, one_mul]
    right_inv P := by
      obtain ⟨w, rfl⟩ := cmUniformization_surjective M P
      rw [hgu', hfu', ← mul_assoc, Units.val_inv_eq_inv_val, mul_inv_cancel₀ u.ne_zero, one_mul]
    map_add' := f.map_add }
  exact ⟨u, e, hf, hg, hfu'⟩

private theorem ordinary_rationalEndSubring_mul_comm {k : Type*} [Field k] [DecidableEq k]
    [IsAlgClosed k] [CharP k 2] (a : k) (ha : a ≠ 0)
    (R : WeierstrassCurve k) [R.IsElliptic] (hR : R = twoReductionModel a)
    (f g : rationalEndSubring k R) : f * g = g * f := by
  subst R
  exact twoReductionModel_rationalEndSubring_mul_comm a ha f g

open scoped Classical in
/-- On a fixed ordinary model at two, the residual action of an analytic
scalar is unchanged when the uniformizing period pair is replaced by a
homothetic pair and the Weierstrass changes are chosen independently. -/
theorem specialized_uniformization_scalar_eq_of_jLattice_eq
    (L M : PeriodPair) (h : L.jLattice = M.jLattice) (c : ℂ)
    (a : complexTwoValuationSubring)
    (ha : residue complexTwoValuationSubring a ≠ 0) :
    let A := complexTwoValuationSubring
    let W := twoReductionModel a
    let V := W.map A.subtype
    let R := W.map (residue A)
    ∀ (hΔ : R.Δ ≠ 0) (γ δ : VariableChange ℂ)
      (hγ : γ • L.weierstrassCurve = V) (hδ : δ • M.weierstrassCurve = V)
      (β : rationalEndSubring ComplexTwoResidue R),
        (∀ w : ℂ, β.val (reduceHom hΔ (levelThreeChangePointAddEquiv γ hγ (cmUniformization L w))) =
          reduceHom hΔ (levelThreeChangePointAddEquiv γ hγ (cmUniformization L (c * w)))) →
        ∀ w : ℂ, β.val (reduceHom hΔ (levelThreeChangePointAddEquiv δ hδ (cmUniformization M w))) =
          reduceHom hΔ (levelThreeChangePointAddEquiv δ hδ (cmUniformization M (c * w))) := by
  classical
  dsimp only
  intro hΔ γ δ hγ hδ β hβ w
  let A := complexTwoValuationSubring
  let W := twoReductionModel a
  let V := W.map A.subtype
  let R := W.map (residue A)
  let e := levelThreeChangePointAddEquiv γ hγ
  let f := levelThreeChangePointAddEquiv δ hδ
  obtain ⟨u, g, hg, hg', hgu⟩ := exists_rational_homothety M L h.symm
  let k := (f.symm.trans g).trans e
  obtain ⟨he, he'⟩ := levelThreeChangePointAddEquiv_rational γ hγ
  obtain ⟨hf, hf'⟩ := levelThreeChangePointAddEquiv_rational δ hδ
  have hk : k.toAddMonoidHom ∈ rationalHomSet ℂ V V :=
    comp_mem_rationalHomSet ℂ _ _ _ (comp_mem_rationalHomSet ℂ _ _ _ hf' hg) he
  have hk' : k.symm.toAddMonoidHom ∈ rationalHomSet ℂ V V :=
    comp_mem_rationalHomSet ℂ _ _ _ he' (comp_mem_rationalHomSet ℂ _ _ _ hg' hf)
  obtain ⟨ν, hν, hv, _⟩ := exists_mem_rationalHomSet_reduceHom_comp_eq_comp_reduceHom W W hΔ hΔ hk
  obtain ⟨ν', _, hv', _⟩ := exists_mem_rationalHomSet_reduceHom_comp_eq_comp_reduceHom W W hΔ hΔ hk'
  let r := reduceHom hΔ
  have hν_apply (P : V.toAffine.Point) : r (k P) = ν (r P) := DFunLike.congr_fun hv P
  have hν'_apply (P : V.toAffine.Point) : r (k.symm P) = ν' (r P) := DFunLike.congr_fun hv' P
  have hleft (P : R.toAffine.Point) : ν' (ν P) = P := by
    obtain ⟨Q, rfl⟩ := reduceHom_surjective_of_isAlgClosed W hΔ P
    rw [← hν_apply, ← hν'_apply, k.symm_apply_apply]
  have hνi : Function.Injective ν := Function.LeftInverse.injective hleft
  let : IsAlgClosed ComplexTwoResidue := complexTwoResidue_isAlgClosed
  let : R.IsElliptic := ⟨isUnit_iff_ne_zero.mpr hΔ⟩
  let ν₀ : rationalEndSubring ComplexTwoResidue R := ⟨ν, Subring.subset_closure hν⟩
  have hmodel : R = twoReductionModel (residue A a) := by ext <;> simp [R, W, twoReductionModel]
  have hν_comm (P : R.toAffine.Point) : ν (β.val P) = β.val (ν P) := by
    have hc := ordinary_rationalEndSubring_mul_comm _ ha R hmodel ν₀ β
    exact DFunLike.congr_fun (congrArg Subtype.val hc) P
  have hcomp (v : ℂ) : k (f (cmUniformization M v)) = e (cmUniformization L ((u : ℂ) * v)) := by
    change e (g (f.symm (f (cmUniformization M v)))) = _
    rw [f.symm_apply_apply, hgu]
  change β.val (r (f (cmUniformization M w))) = r (f (cmUniformization M (c * w)))
  apply hνi
  rw [hν_comm, ← hν_apply, ← hν_apply, hcomp, hcomp, hβ]
  congr 3
  ring

end NewmanParity
