import NewmanParity.CMTwoTorsionSpecialization
import NewmanParity.CMEndomorphismMaximality

/-!
# Which actual CM eigenspace collapses at two

The specialized order generator acts by zero or one on the unique
nonidentity residue two-torsion point. Its action distinguishes which of
the two original geometric CM eigenspaces reduces to the identity.
The identification here is by the action on the reduced point, without
choosing a numerical label for the common place.
-/

open IsLocalRing WeierstrassCurve UpperHalfPlane
open scoped PeriodPair

namespace NewmanParity

private theorem twoTorsion_specialization_of_idempotent {G H : Type*}
    [AddCommGroup G] [AddCommGroup H]
    (f : G →+ H) (α : G →+ G) (β : H →+ H)
    (hcomm : ∀ P, f (α P) = β (f P))
    (hi : ∀ P : G, (2 : ℕ) • P = 0 → α (α P) = α P)
    (hn0 : ∃ P : G, (2 : ℕ) • P = 0 ∧ α P ≠ 0)
    (hn1 : ∃ P : G, (2 : ℕ) • P = 0 ∧ α P ≠ P)
    (C : G) (hc : ∀ P, (2 : ℕ) • P = 0 → f P = 0 → P = 0 ∨ P = C)
    (T : H) (hT : T ≠ 0) (hT₂ : (2 : ℕ) • T = 0)
    (ht : ∀ Q, (2 : ℕ) • Q = 0 → Q = 0 ∨ Q = T) :
    ((β T = 0) ∧ ∀ P, (2 : ℕ) • P = 0 → (f P = 0 ↔ α P = P)) ∨
      ((β T = T) ∧ ∀ P, (2 : ℕ) • P = 0 → (f P = 0 ↔ α P = 0)) := by
  have hmaps (P : G) (hP : (2 : ℕ) • P = 0) : f P = 0 ∨ f P = T :=
    ht _ (by rw [← map_nsmul, hP, map_zero])
  obtain ⟨P, hP, hnP⟩ := hn0
  obtain ⟨Q, hQ, hnQ⟩ := hn1
  let U := α P
  let V := Q - α Q
  have hU0 : U ≠ 0 := hnP
  have hV0 : V ≠ 0 := fun h ↦ hnQ (sub_eq_zero.mp h).symm
  have hU : α U = U := hi P hP
  have hV : α V = 0 := by dsimp only [V]; rw [map_sub, hi Q hQ, sub_self]
  have h₂U : (2 : ℕ) • U = 0 := by rw [← map_nsmul, hP, map_zero]
  have h₂V : (2 : ℕ) • V = 0 := by
    dsimp only [V]
    rw [nsmul_sub, ← map_nsmul, hQ, map_zero, sub_self]
  have hβ₂ : (2 : ℕ) • β T = 0 := by rw [← map_nsmul, hT₂, map_zero]
  rcases ht _ hβ₂ with h0 | h1
  · left
    refine ⟨h0, ?_⟩
    have hu : f U = 0 := by
      refine (hmaps U h₂U).resolve_right fun hUt ↦ hT ?_
      rw [← hUt, ← hU, hcomm, hUt, h0]
    have hUC := (hc U h₂U hu).resolve_left hU0
    intro X hX
    constructor
    · intro hX'
      rcases hc X hX hX' with rfl | rfl
      · exact map_zero _
      · rw [← hUC, hU]
    · intro hX'
      refine (hmaps X hX).resolve_right fun he ↦ hT ?_
      rw [← he, ← hX', hcomm, he, h0]
  · right
    refine ⟨h1, ?_⟩
    have hv : f V = 0 := by
      refine (hmaps V h₂V).resolve_right fun hVt ↦ hT ?_
      rw [← h1, ← hVt, ← hcomm, hV, map_zero]
    have hVC := (hc V h₂V hv).resolve_left hV0
    intro X hX
    constructor
    · intro hX'
      rcases hc X hX hX' with rfl | rfl
      · exact map_zero _
      · rw [← hVC, hV]
    · intro hX'
      refine (hmaps X hX).resolve_right fun he ↦ hT ?_
      rw [← h1, ← he, ← hcomm, hX', map_zero]

private theorem PositiveCMForm.omega_twoTorsion_not_scalar {D : ℕ}
    (Q : PositiveCMForm D) (hd : 0 < D) (hD : D % 24 = 23)
    (α : (PeriodPair.ofTau (Q.point hd)).weierstrassCurve.toAffine.Point →+
      (PeriodPair.ofTau (Q.point hd)).weierstrassCurve.toAffine.Point)
    (hα : ∀ w : ℂ, α (cmUniformization (PeriodPair.ofTau (Q.point hd)) w) =
      cmUniformization (PeriodPair.ofTau (Q.point hd))
        (cmComplexEmbedding D QuadraticAlgebra.omega * w)) (m : ℤ) :
    ∃ P, (2 : ℕ) • P = 0 ∧ α P ≠ m • P := by
  classical
  let L := PeriodPair.ofTau (Q.point hd)
  let τ : ℂ := Q.point hd
  let Ω := cmComplexEmbedding D QuadraticAlgebra.omega
  have hL : L.lattice = cmPeriodSpan (Q.point hd) := periodPair_ofTau_lattice _
  by_contra! h
  have hl (z : ℂ) (hz : z ∈ L.lattice) : (Ω - m) * (z / 2) ∈ L.lattice := by
    have h₂ : (2 : ℕ) • cmUniformization L (z / 2) = 0 := by
      rw [← map_nsmul, cmUniformization_eq_zero_iff, nsmul_eq_mul,
        show ((2 : ℕ) : ℂ) * (z / 2) = z by push_cast; ring]
      exact hz
    have hh := h _ h₂
    rw [hα, ← map_zsmul, ← sub_eq_zero, ← map_sub, cmUniformization_eq_zero_iff,
      zsmul_eq_mul, ← sub_mul] at hh
    exact hh
  have hτ : τ ∈ L.lattice := by
    rw [hL, mem_cmPeriodSpan]
    exact ⟨1, 0, by simp [τ]⟩
  have h1 : (1 : ℂ) ∈ L.lattice := by
    rw [hL, mem_cmPeriodSpan]
    exact ⟨0, 1, by simp⟩
  have hτ' := hl τ hτ
  have h1' := hl 1 h1
  rw [hL, mem_cmPeriodSpan] at hτ' h1'
  obtain ⟨r, s, hrs⟩ := hτ'
  obtain ⟨u, v, huv⟩ := h1'
  have hcoef (a b c d : ℤ)
      (he : (a : ℂ) * τ + (b : ℂ) = (c : ℂ) * τ + (d : ℂ)) : a = c ∧ b = d := by
    have hIm := congrArg Complex.im he
    simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
      zero_mul, add_zero] at hIm
    have ha : a = c := by
      exact_mod_cast mul_right_cancel₀ (show τ.im ≠ 0 from (Q.point hd).im_pos.ne') hIm
    refine ⟨ha, ?_⟩
    rw [ha, add_right_inj] at he
    exact_mod_cast he
  have hr : 2 * r = Q.orderConstant - Q.b - m := by
    apply (hcoef (2 * r) (2 * s) (Q.orderConstant - Q.b - m) (-Q.c) ?_).1
    push_cast
    have hω := Q.embeddedOmega_mul_point hd hD
    change Ω * τ = _ at hω
    change (r : ℂ) * τ + (s : ℂ) = (Ω - (m : ℂ)) * (τ / 2) at hrs
    linear_combination 2 * hrs + hω
  have hv : 2 * v = Q.orderConstant - m := by
    apply (hcoef (2 * u) (2 * v) Q.a (Q.orderConstant - m) ?_).2
    push_cast
    have hω := Q.embeddedOmega hd hD
    change Ω = _ at hω
    change (u : ℂ) * τ + (v : ℂ) = (Ω - (m : ℂ)) * (1 / 2) at huv
    linear_combination 2 * huv + hω
  have := Q.two_mul_orderConstant hD
  omega

open scoped Classical in
/-- The two possible actions of the specialized generator on the nonidentity
residue point give opposite labels for the collapsing generic CM line. This
is an assertion about actual analytic uniformization and geometric reduction. -/
noncomputable abbrev CMGeometricTwoEigenspaces {D : ℕ} (Q : PositiveCMForm D)
    (hd : 0 < D) (hD : D % 24 = 23) (hsq : Squarefree D) : Prop :=
  let A := complexTwoValuationSubring
  let L := PeriodPair.ofTau (Q.point hd)
  ∃ a : integralClosure ℤ ℂ,
    let aA := complexIntegralToValuationSubring A a
    let W := twoReductionModel aA
    let V := W.map A.subtype
    let R := W.map (residue A)
    ∃ (hΔ : R.Δ ≠ 0) (_ : R.IsElliptic),
      R.j = cmClassJResidue hD hsq (Q.idealClass hd hD hsq) ∧ residue A aA ≠ 0 ∧
      ∃ (γ : VariableChange ℂ) (hγ : γ • L.weierstrassCurve = V)
        (e : L.weierstrassCurve.toAffine.Point ≃+ V.toAffine.Point)
        (α : L.weierstrassCurve.toAffine.Point →+ L.weierstrassCurve.toAffine.Point)
        (ρ : CMOrder D ≃+* rationalEndSubring ComplexTwoResidue R),
        let r := (reduceHom hΔ).comp e.toAddMonoidHom
        let β := (ρ QuadraticAlgebra.omega).val
        (∀ P, e P = (Affine.Point.equivOfVariableChangeEq hγ).symm P) ∧
        (∀ w : ℂ, α (cmUniformization L w) =
          cmUniformization L (cmComplexEmbedding D QuadraticAlgebra.omega * w)) ∧
        (∀ P, r (α P) = β (r P)) ∧
        ∃ T : R.toAffine.Point, T ≠ 0 ∧ (2 : ℕ) • T = 0 ∧
          (∀ U : R.toAffine.Point, (2 : ℕ) • U = 0 → U = 0 ∨ U = T) ∧
          (∃ P, (2 : ℕ) • P = 0 ∧ r P = T) ∧
          ((β T = 0 ∧ ∀ P, (2 : ℕ) • P = 0 → (r P = 0 ↔ α P = P)) ∨
            (β T = T ∧ ∀ P, (2 : ℕ) • P = 0 → (r P = 0 ↔ α P = 0)))

/-- On one actual good model at the common place, specialization of the
maximal order classifies the collapsing geometric two-torsion eigenspace. -/
theorem PositiveCMForm.exists_cmGeometricTwoEigenspaces {D : ℕ} (Q : PositiveCMForm D)
    (hd : 0 < D) (hD : D % 24 = 23) (hsq : Squarefree D) :
    CMGeometricTwoEigenspaces Q hd hD hsq := by
  classical
  let A := complexTwoValuationSubring
  let L := PeriodPair.ofTau (Q.point hd)
  let : IsAlgClosed ComplexTwoResidue := complexTwoResidue_isAlgClosed
  obtain ⟨a, hΔ, hRe, hj, ha, γ, hγ, e, ρ, he, hρ⟩ :=
    Q.exists_cmOrder_equiv_rationalEndSubring hd hD hsq
  obtain ⟨α, _, hα⟩ := Q.exists_omega_rationalHomSet hd hD hsq
  let aA := complexIntegralToValuationSubring A a
  let W := twoReductionModel aA
  let r := (reduceHom hΔ).comp e.toAddMonoidHom
  let β := (ρ QuadraticAlgebra.omega).val
  have hcomm (P : L.weierstrassCurve.toAffine.Point) : r (α P) = β (r P) := by
    obtain ⟨w, rfl⟩ := cmUniformization_surjective L P
    change reduceHom hΔ (e (α (cmUniformization L w))) = _
    rw [hα]
    exact (hρ w).symm
  have hi (P : L.weierstrassCurve.toAffine.Point) (hP : (2 : ℕ) • P = 0) :
      α (α P) = α P := by
    have h := cmOmegaPointHom_relation D L α hα P
    have hEven : cmShift D % 2 = 0 := by unfold cmShift; omega
    have hkill : cmShift D • P = 0 := by
      rw [show cmShift D = (cmShift D / 2) * 2 by omega, mul_smul, hP, nsmul_zero]
    rwa [hkill, add_zero] at h
  have h0 := Q.omega_twoTorsion_not_scalar hd hD α hα 0
  have h1 := Q.omega_twoTorsion_not_scalar hd hD α hα 1
  obtain ⟨C, _, _, _, hc⟩ := twoReductionModel_exists_collapsing_twoTorsion A aA hΔ ha
  have hc' (P : L.weierstrassCurve.toAffine.Point) (hP : (2 : ℕ) • P = 0) (hr : r P = 0) :
      P = 0 ∨ P = e.symm C := by
    have h₂ : (2 : ℕ) • e P = 0 := by rw [← map_nsmul, hP, map_zero]
    rcases hc (e P) h₂ hr with hh | hh
    · exact Or.inl (e.map_eq_zero_iff.mp hh)
    · exact Or.inr (by rw [← hh, e.symm_apply_apply])
  obtain ⟨T, hT, h₂T, ht⟩ := twoReductionModel_residue_twoTorsion A aA hΔ ha
  obtain ⟨U, h₂U, hU⟩ := twoReductionModel_reduceHom_surjOn_twoTorsion A aA hΔ ha h₂T
  have h₂P : (2 : ℕ) • e.symm U = 0 := by
    rw [← map_nsmul, show (2 : ℕ) • U = 0 from h₂U, map_zero]
  have hP : r (e.symm U) = T := by
    change reduceHom hΔ (e (e.symm U)) = T
    simpa only [e.apply_symm_apply] using hU
  have h := twoTorsion_specialization_of_idempotent r α β hcomm hi
    (by simpa only [zero_zsmul] using h0) (by simpa only [one_zsmul] using h1)
    (e.symm C) hc' T hT h₂T ht
  exact ⟨a, hΔ, hRe, hj, ha, γ, hγ, e, α, ρ, he, hα, hcomm,
    T, hT, h₂T, ht, ⟨e.symm U, h₂P, hP⟩, h⟩

end NewmanParity
