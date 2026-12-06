import NewmanParity.LevelThreeAnalyticDual
import NewmanParity.LevelThreeAnalyticTateComparison
import Theorems.Thm_WeierstrassCurve_comp_mem_rationalHomSet
import Theorems.Thm_WeierstrassCurve_exists_mem_rationalHomSet_reduceHom_comp_eq_comp_reduceHom

/-!
# Good reduction of the actual analytic dual maps

Conjugate both maps by the same marked coordinate change defining the integral
source and target. Rational specialization preserves both compositions with
multiplication by three.
-/

open IsLocalRing UpperHalfPlane WeierstrassCurve
open scoped PeriodPair

namespace NewmanParity

section Reduction

variable {F : Type*} [Field F] [IsAlgClosed F] [DecidableEq F] {A : ValuationSubring F}
variable [DecidableEq (ResidueField A)]

/-- Good reduction of two rational point maps preserves both given
multiplication-by-`n` composites. -/
theorem exists_specialized_rationalDual (W V : WeierstrassCurve A)
    (hW : (W.map (residue A)).Δ ≠ 0) (hV : (V.map (residue A)).Δ ≠ 0)
    {φ : (W.map A.subtype).toAffine.Point →+ (V.map A.subtype).toAffine.Point}
    {ψ : (V.map A.subtype).toAffine.Point →+ (W.map A.subtype).toAffine.Point}
    (hφ : φ ∈ rationalHomSet F (W.map A.subtype) (V.map A.subtype))
    (hψ : ψ ∈ rationalHomSet F (V.map A.subtype) (W.map A.subtype)) (n : ℕ)
    (h₁ : ∀ P, ψ (φ P) = n • P) (h₂ : ∀ Q, φ (ψ Q) = n • Q) :
    ∃ (f : (W.map (residue A)).toAffine.Point →+ (V.map (residue A)).toAffine.Point)
        (g : (V.map (residue A)).toAffine.Point →+ (W.map (residue A)).toAffine.Point),
      f ∈ rationalHomSet (ResidueField A) (W.map (residue A)) (V.map (residue A)) ∧
      g ∈ rationalHomSet (ResidueField A) (V.map (residue A)) (W.map (residue A)) ∧
      (∀ P, reduceHom hV (φ P) = f (reduceHom hW P)) ∧
      (∀ Q, reduceHom hW (ψ Q) = g (reduceHom hV Q)) ∧
      (∀ P, g (f P) = n • P) ∧ (∀ Q, f (g Q) = n • Q) := by
  obtain ⟨f, hf, hfcomp, _⟩ :=
    exists_mem_rationalHomSet_reduceHom_comp_eq_comp_reduceHom W V hW hV hφ
  obtain ⟨g, hg, hgcomp, _⟩ :=
    exists_mem_rationalHomSet_reduceHom_comp_eq_comp_reduceHom V W hV hW hψ
  change (W.map (residue A)).toAffine.Point →+ (V.map (residue A)).toAffine.Point at f
  change (V.map (residue A)).toAffine.Point →+ (W.map (residue A)).toAffine.Point at g
  have hF (P : (W.map A.subtype).toAffine.Point) : reduceHom hV (φ P) = f (reduceHom hW P) :=
    DFunLike.congr_fun hfcomp P
  have hG (Q : (V.map A.subtype).toAffine.Point) : reduceHom hW (ψ Q) = g (reduceHom hV Q) :=
    DFunLike.congr_fun hgcomp Q
  refine ⟨f, g, hf, hg, hF, hG, ?_, ?_⟩
  · intro P
    obtain ⟨Q, rfl⟩ := reduceHom_surjective_of_isAlgClosed W hW P
    rw [← hF, ← hG, h₁, map_nsmul]
  · intro Q
    obtain ⟨P, rfl⟩ := reduceHom_surjective_of_isAlgClosed V hV Q
    rw [← hG, ← hF, h₂, map_nsmul]

end Reduction

open scoped Classical in
/-- The two rational analytic maps in the same transformed source and target
coordinates. Their compositions are the genuine multiplication by three maps. -/
theorem exists_levelThreeChangedAnalyticQuotient_dual (z : ℍ) (C : VariableChange ℂ)
    {U V : WeierstrassCurve ℂ}
    (hU : C • (PeriodPair.ofTau z).weierstrassCurve = U)
    (hV : C • (levelThreeQuotientPeriod z).weierstrassCurve = V) :
    let L := PeriodPair.ofTau z
    let M := levelThreeQuotientPeriod z
    let e := levelThreeChangePointAddEquiv C hU
    let f := levelThreeChangePointAddEquiv C hV
    ∃ (φ : U.toAffine.Point →+ V.toAffine.Point) (ψ : V.toAffine.Point →+ U.toAffine.Point),
      φ ∈ rationalHomSet ℂ U V ∧ ψ ∈ rationalHomSet ℂ V U ∧
      (∀ w, φ (e (cmUniformization L w)) = f (cmUniformization M w)) ∧
      (∀ w, ψ (f (cmUniformization M w)) = e (cmUniformization L (3 * w))) ∧
      (∀ P, ψ (φ P) = (3 : ℕ) • P) ∧ (∀ Q, φ (ψ Q) = (3 : ℕ) • Q) := by
  let L := PeriodPair.ofTau z
  let M := levelThreeQuotientPeriod z
  let e := levelThreeChangePointAddEquiv C hU
  let f := levelThreeChangePointAddEquiv C hV
  obtain ⟨φ, hφ, ψ, hψ, hF, hG, hGF, hFG, _⟩ := exists_levelThreeAnalyticQuotient_dual z
  change L.weierstrassCurve.toAffine.Point →+ M.weierstrassCurve.toAffine.Point at φ
  change M.weierstrassCurve.toAffine.Point →+ L.weierstrassCurve.toAffine.Point at ψ
  let u : U.toAffine.Point →+ V.toAffine.Point :=
    f.toAddMonoidHom.comp (φ.comp e.symm.toAddMonoidHom)
  let v : V.toAffine.Point →+ U.toAffine.Point :=
    e.toAddMonoidHom.comp (ψ.comp f.symm.toAddMonoidHom)
  obtain ⟨he, he'⟩ := levelThreeChangePointAddEquiv_rational C hU
  obtain ⟨hf, hf'⟩ := levelThreeChangePointAddEquiv_rational C hV
  have hu : u ∈ rationalHomSet ℂ U V :=
    comp_mem_rationalHomSet ℂ U M.weierstrassCurve V
      (comp_mem_rationalHomSet ℂ U L.weierstrassCurve M.weierstrassCurve he' hφ) hf
  have hv : v ∈ rationalHomSet ℂ V U :=
    comp_mem_rationalHomSet ℂ V L.weierstrassCurve U
      (comp_mem_rationalHomSet ℂ V M.weierstrassCurve L.weierstrassCurve hf' hψ) he
  have hu' (P : L.weierstrassCurve.toAffine.Point) : u (e P) = f (φ P) := by
    change f (φ (e.symm (e P))) = _
    rw [e.symm_apply_apply]
  have hv' (Q : M.weierstrassCurve.toAffine.Point) : v (f Q) = e (ψ Q) := by
    change e (ψ (f.symm (f Q))) = _
    rw [f.symm_apply_apply]
  refine ⟨u, v, hu, hv, ?_, ?_, ?_, ?_⟩
  · intro w
    rw [hu']
    exact congrArg f (hF w)
  · intro w
    rw [hv']
    exact congrArg e (hG w)
  · intro P
    obtain ⟨P, rfl⟩ := e.surjective P
    rw [hu', hv']
    have h : e ((3 : ℕ) • P) = (3 : ℕ) • e P := map_nsmul e 3 P
    exact (congrArg e (hGF P)).trans h
  · intro Q
    obtain ⟨Q, rfl⟩ := f.surjective Q
    rw [hv', hu']
    have h : f ((3 : ℕ) • Q) = (3 : ℕ) • f Q := map_nsmul f 3 Q
    exact (congrArg f (hFG Q)).trans h

end NewmanParity
