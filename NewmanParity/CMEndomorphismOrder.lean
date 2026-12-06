import NewmanParity.CMEndomorphismReduction
import Theorems.Thm_WeierstrassCurve_add_mem_rationalHomSet

/-!
# Faithful action of the full CM order on the residue curve

Specialization preserves the actual multiplication maps, so the additive
point group of the residue curve has no common nonzero integer annihilator.
The quadratic relation then gives a faithful rational action of the full CM
order: multiplying any kernel element by its conjugate reduces injectivity to
nonvanishing of its integral norm.
-/

open IsLocalRing WeierstrassCurve
open scoped PeriodPair

namespace NewmanParity

private theorem nsmul_id_mem_rationalHomSet {k : Type*} [Field k] [IsAlgClosed k] [DecidableEq k]
    (W : WeierstrassCurve k) [W.IsElliptic] (n : ℕ) :
    n • AddMonoidHom.id W.toAffine.Point ∈ rationalHomSet k W W := by
  induction n with
  | zero => exact zero_mem_rationalHomSet k W W
  | succ n ih =>
    rw [succ_nsmul]
    exact add_mem_rationalHomSet k W W ih (id_mem_rationalHomSet k W)

private theorem periodPair_exists_nsmul_ne_zero (L : PeriodPair) {n : ℕ} (hn : n ≠ 0) :
    ∃ P : L.weierstrassCurve.toAffine.Point, n • P ≠ 0 := by
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  refine ⟨cmUniformization L ((L.ω₁ / 2) / n), ?_⟩
  rw [← map_nsmul, nsmul_eq_mul, mul_comm (n : ℂ), div_mul_cancel₀ _ hnC]
  exact fun h => L.ω₁_div_two_notMem_lattice ((cmUniformization_eq_zero_iff L _).mp h)

private theorem residue_mul_ne_zero {W : WeierstrassCurve complexTwoValuationSubring}
    (hΔ : (W.map (residue complexTwoValuationSubring)).Δ ≠ 0) (L : PeriodPair)
    (e : L.weierstrassCurve.toAffine.Point ≃+
      (W.map complexTwoValuationSubring.subtype).toAffine.Point)
    [DecidableEq ComplexTwoResidue] {n : ℕ} (hn : n ≠ 0) :
    ∃ P : (W.map (residue complexTwoValuationSubring)).toAffine.Point, n • P ≠ 0 := by
  let A := complexTwoValuationSubring
  let V := W.map A.subtype
  let R := W.map (residue A)
  let μ : V.toAffine.Point →+ V.toAffine.Point := n • AddMonoidHom.id _
  have hm : μ ≠ 0 := by
    obtain ⟨P, hP⟩ := periodPair_exists_nsmul_ne_zero L hn
    intro hz
    apply hP
    apply e.injective
    rw [map_nsmul, map_zero]
    exact DFunLike.congr_fun hz (e P)
  have hVi : V.IsElliptic := by
    apply (isElliptic_iff _).mpr
    apply isUnit_iff_ne_zero.mpr
    rw [map_Δ]
    exact fun hz => hΔ (by rw [map_Δ, A.subtype_injective (hz.trans (map_zero _).symm), map_zero])
  obtain ⟨ν, _, hν, hnν⟩ := exists_mem_rationalHomSet_reduceHom_comp_eq_comp_reduceHom W W hΔ hΔ
    (nsmul_id_mem_rationalHomSet V n)
  change R.toAffine.Point →+ R.toAffine.Point at ν
  have he : ν = n • AddMonoidHom.id _ := by
    ext P
    obtain ⟨Q, rfl⟩ := reduceHom_surjective_of_isAlgClosed W hΔ P
    exact (DFunLike.congr_fun hν Q).symm.trans (map_nsmul (reduceHom hΔ) n Q)
  by_contra h
  push Not at h
  apply hnν hm
  rw [he]
  ext P
  exact h P

private theorem cmOrder_norm_ne_zero (D : ℕ) (x : CMOrder D) (hx : x ≠ 0) :
    QuadraticAlgebra.norm x ≠ 0 := by
  intro hz
  have hi : (1 : ℤ) ≤ cmShift D := by unfold cmShift; omega
  have h := hz
  simp only [QuadraticAlgebra.norm_def, one_mul, neg_mul, sub_neg_eq_add] at h
  have him : x.im = 0 := by
    by_contra hne
    have hp : 0 < x.im ^ 2 := sq_pos_of_ne_zero hne
    nlinarith [sq_nonneg (2 * x.re + x.im), mul_nonneg (sub_nonneg.mpr hi) hp.le]
  have hre : x.re = 0 := by simpa [him] using h
  exact hx (QuadraticAlgebra.ext hre him)

open scoped Classical in
/-- Specialization of the analytic multiplier by `ω` extends to a faithful
ring homomorphism from the full CM order into the geometric rational endomorphism
ring. Here the residue field is algebraically closed, not merely the field of
definition of the particular class invariant. -/
theorem PositiveCMForm.exists_injective_cmOrder_to_rationalEndSubring {D : ℕ} (Q : PositiveCMForm D)
    (hd : 0 < D) (hD : D % 24 = 23) (hsq : Squarefree D) :
    let L := PeriodPair.ofTau (Q.point hd)
    let A := complexTwoValuationSubring
    ∃ a : integralClosure ℤ ℂ,
      let W := twoReductionModel (complexIntegralToValuationSubring A a)
      let V := W.map A.subtype
      let R := W.map (residue A)
      ∃ (hΔ : R.Δ ≠ 0) (_ : R.IsElliptic),
        R.j = cmClassJResidue hD hsq (Q.idealClass hd hD hsq) ∧
        ∃ (γ : VariableChange ℂ) (hγ : γ • L.weierstrassCurve = V)
          (e : L.weierstrassCurve.toAffine.Point ≃+ V.toAffine.Point)
          (ρ : CMOrder D →+* rationalEndSubring ComplexTwoResidue R),
          (∀ P, e P = (Affine.Point.equivOfVariableChangeEq hγ).symm P) ∧
          Function.Injective ρ ∧
          ∀ w : ℂ, (ρ QuadraticAlgebra.omega).val (reduceHom hΔ (e (cmUniformization L w))) =
            reduceHom hΔ
              (e (cmUniformization L (cmComplexEmbedding D QuadraticAlgebra.omega * w))) := by
  let L := PeriodPair.ofTau (Q.point hd)
  let A := complexTwoValuationSubring
  obtain ⟨a, hΔ, hRi, hR, γ, hγ, α, e, β, he, _, hα, _, _, hβ, hb, _, hrel⟩ :=
    Q.exists_reduced_omega_rationalHomSet hd hD hsq
  let W := twoReductionModel (complexIntegralToValuationSubring A a)
  let V := W.map A.subtype
  let R := W.map (residue A)
  change L.weierstrassCurve.toAffine.Point ≃+ V.toAffine.Point at e
  change L.weierstrassCurve.toAffine.Point →+ L.weierstrassCurve.toAffine.Point at α
  change R.toAffine.Point →+ R.toAffine.Point at β
  let End := rationalEndSubring ComplexTwoResidue R
  let b : End := ⟨β, Subring.subset_closure hβ⟩
  have hbmul : b * b = (-(cmShift D : ℤ)) • (1 : End) + (1 : ℤ) • b := by
    apply Subtype.ext
    ext P
    change R.toAffine.Point at P
    change β (β P) = -(cmShift D : ℤ) • P + (1 : ℤ) • β P
    rw [one_zsmul, neg_smul, add_comm, ← sub_eq_add_neg, eq_sub_iff_add_eq]
    exact hrel P
  let ρ : CMOrder D →ₐ[ℤ] End := QuadraticAlgebra.lift ⟨b, hbmul⟩
  have hinj : Function.Injective ρ := by
    refine (injective_iff_map_eq_zero' ρ).mpr fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ hx.symm ▸ map_zero ρ⟩
    by_contra hne
    have hn : QuadraticAlgebra.norm x ≠ 0 := cmOrder_norm_ne_zero D x hne
    have hz : ((QuadraticAlgebra.norm x : ℤ) : End) = 0 := by
      rw [← map_intCast ρ]
      change ρ (algebraMap ℤ (CMOrder D) (QuadraticAlgebra.norm x)) = 0
      rw [QuadraticAlgebra.algebraMap_norm_eq_mul_star, map_mul, hx, zero_mul]
    have hz' : (↑((QuadraticAlgebra.norm x : ℤ).natAbs) : End) = 0 := by
      let m := (QuadraticAlgebra.norm x).natAbs
      have hm : QuadraticAlgebra.norm x = (m : ℤ) ∨ QuadraticAlgebra.norm x = -(m : ℤ) :=
        Int.natAbs_eq x.norm
      change (m : End) = 0
      rcases hm with h | h
      · simpa only [h, Int.cast_natCast] using hz
      · exact neg_eq_zero.mp (by simpa only [h, Int.cast_neg, Int.cast_natCast] using hz)
    obtain ⟨P, hP⟩ := residue_mul_ne_zero hΔ L e (Int.natAbs_ne_zero.mpr hn)
    apply hP
    exact DFunLike.congr_fun (congrArg Subtype.val hz') P
  have hω : ρ QuadraticAlgebra.omega = b := by
    rw [QuadraticAlgebra.lift_apply_apply]
    simp
  refine ⟨a, hΔ, hRi, hR, γ, hγ, e, ρ.toRingHom, he, hinj, fun w ↦ ?_⟩
  change (ρ QuadraticAlgebra.omega).val (reduceHom hΔ (e (cmUniformization L w))) = _
  rw [hω]
  change β (reduceHom hΔ (e (cmUniformization L w))) = _
  rw [← hb, hα]

end NewmanParity
