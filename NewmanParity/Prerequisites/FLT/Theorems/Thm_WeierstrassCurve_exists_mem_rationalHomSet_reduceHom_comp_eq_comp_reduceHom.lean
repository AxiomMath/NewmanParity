/- Copyright and license notices are in the accompanying NOTICE and LICENSE files. -/
/- Adapted from the vendored FLT source: also expose the proved surjectivity of point reduction. -/

import Mathlib
import Definitions.Def_WeierstrassCurve_RationalEnd
import Definitions.Def_WeierstrassCurve_ReduceHom
import P2M.Util
import P2M.Sol.S_WeierstrassCurve_exists_mem_rationalHomSet_reduceHom_comp_eq_comp_reduceHom

/-- Good reduction specializes a rational point homomorphism, and preserves nonzero maps. -/
theorem WeierstrassCurve.exists_mem_rationalHomSet_reduceHom_comp_eq_comp_reduceHom {L : Type*} [Field L] [IsAlgClosed L] [DecidableEq L] {A : ValuationSubring L} [DecidableEq (IsLocalRing.ResidueField A)] (E₁ E₂ : WeierstrassCurve A) (hΔ₁ : (E₁.map (IsLocalRing.residue A)).Δ ≠ 0) (hΔ₂ : (E₂.map (IsLocalRing.residue A)).Δ ≠ 0) {μ : (E₁.map A.subtype).toAffine.Point →+ (E₂.map A.subtype).toAffine.Point} (hμ : μ ∈ WeierstrassCurve.rationalHomSet L (E₁.map A.subtype) (E₂.map A.subtype)) : ∃ ν ∈ WeierstrassCurve.rationalHomSet (IsLocalRing.ResidueField A) (E₁.map (IsLocalRing.residue A)) (E₂.map (IsLocalRing.residue A)), (WeierstrassCurve.reduceHom hΔ₂).comp μ = AddMonoidHom.comp ν (WeierstrassCurve.reduceHom hΔ₁) ∧ (μ ≠ 0 → ν ≠ 0) := by p2m_exact_reverting @_root_.P2MW.S_WeierstrassCurve_exists_mem_rationalHomSet_reduceHom_comp_eq_comp_reduceHom.solution

/-- Every residue point of a good model over a valuation ring of an algebraically
closed field lifts to a point on the generic fiber. -/
theorem WeierstrassCurve.reduceHom_surjective_of_isAlgClosed {L : Type*} [Field L]
    [IsAlgClosed L] [DecidableEq L] {A : ValuationSubring L}
    [DecidableEq (IsLocalRing.ResidueField A)] (E : WeierstrassCurve A)
    (hΔ : (E.map (IsLocalRing.residue A)).Δ ≠ 0) :
    Function.Surjective (WeierstrassCurve.reduceHom hΔ) :=
  P2MW.S_WeierstrassCurve_exists_mem_rationalHomSet_reduceHom_comp_eq_comp_reduceHom.WeierstrassCurve.ReduceRationalHom.reduceHom_surjective E hΔ
