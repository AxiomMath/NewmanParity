import NewmanParity.CMPrimeIdealAction
import NewmanParity.CMPeriodPairs
import Theorems.Thm_PeriodPair_exists_mem_rationalHomSet_forall_apply_toPoint_eq_toPoint_mul

/-!
# Rational maps realizing the two marked CM quotients

The actual uniformization identifies the selected kernel with the two
point equations `[n]P = 0` and `[ω]P = [m]P`. These equations are preserved
by a coefficient isomorphism of the rational maps.
-/

open UpperHalfPlane WeierstrassCurve NumberField
open scoped PeriodPair nonZeroDivisors

namespace NewmanParity

/-- The additive complex uniformization of the corresponding Weierstrass curve. -/
noncomputable def cmUniformization (L : PeriodPair) : ℂ →+ L.weierstrassCurve.toAffine.Point :=
  AddMonoidHom.mk' (L.toPoint L.discriminant_ne_zero)
    (L.isUniformization_toPoint L.discriminant_ne_zero).1

/-- The uniformization is surjective onto the actual points of the curve. -/
theorem cmUniformization_surjective (L : PeriodPair) : Function.Surjective (cmUniformization L) :=
  (L.isUniformization_toPoint L.discriminant_ne_zero).2.1

/-- The kernel of uniformization is the period lattice. -/
theorem cmUniformization_eq_zero_iff (L : PeriodPair) (w : ℂ) :
    cmUniformization L w = 0 ↔ w ∈ L.lattice :=
  ⟨(L.isUniformization_toPoint L.discriminant_ne_zero).2.2 w,
    fun hw ↦ L.toPoint_of_mem L.discriminant_ne_zero hw⟩

/-- For periods `(τ,1)` the uniformizing lattice is the normalized CM lattice. -/
theorem periodPair_ofTau_lattice (z : ℍ) : (PeriodPair.ofTau z).lattice = cmPeriodSpan z := by
  change Submodule.span ℤ {(PeriodPair.ofTau z).ω₁, (PeriodPair.ofTau z).ω₂} = _
  rw [PeriodPair.ofTau_ω₁, PeriodPair.ofTau_ω₂, cmPeriodSpan]

/-- Rescaling by `n` identifies the lattice obtained by adjoining `1/n`
with the normalized period lattice of `nτ`. -/
theorem mem_periodPair_lattice_scalePoint_iff (z : ℍ) (n : ℕ) (hn : 0 < n) (w : ℂ) :
    (n : ℂ) * w ∈ (PeriodPair.ofTau (scalePoint n hn z)).lattice ↔
      w ∈ Submodule.span ℤ {(z : ℂ), 1 / (n : ℂ)} := by
  rw [periodPair_ofTau_lattice, mem_cmPeriodSpan, Submodule.mem_span_pair]
  simp only [coe_scalePoint, zsmul_eq_mul]
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have he (r s : ℤ) : (n : ℂ) * ((r : ℂ) * (z : ℂ) + (s : ℂ) * (1 / (n : ℂ))) =
      (r : ℂ) * ((n : ℂ) * (z : ℂ)) + (s : ℂ) := by
    rw [mul_add, mul_left_comm (n : ℂ) (r : ℂ), mul_left_comm (n : ℂ) (s : ℂ),
      mul_one_div_cancel hnC, mul_one]
  constructor
  · rintro ⟨r, s, hrs⟩
    exact ⟨r, s, mul_left_cancel₀ hnC ((he r s).trans hrs)⟩
  · rintro ⟨r, s, rfl⟩
    exact ⟨r, s, (he r s).symm⟩

/-- The selected `n` quotient is a rational point map of the actual uniformized
curves, with its kernel described by the enlarged lattice. -/
theorem exists_levelQuotient_rationalHomSet (z : ℍ) (n : ℕ) (hn : 0 < n) :
    let L := PeriodPair.ofTau z
    let M := PeriodPair.ofTau (scalePoint n hn z)
    ∃ φ ∈ rationalHomSet ℂ L.weierstrassCurve M.weierstrassCurve,
      Function.Surjective φ ∧
      ∀ w : ℂ, φ (cmUniformization L w) = 0 ↔
        w ∈ Submodule.span ℤ {(z : ℂ), 1 / (n : ℂ)} := by
  let L := PeriodPair.ofTau z
  let M := PeriodPair.ofTau (scalePoint n hn z)
  have hstable (w : ℂ) (hw : w ∈ L.lattice) : (n : ℂ) * w ∈ M.lattice := by
    rw [periodPair_ofTau_lattice, mem_cmPeriodSpan] at hw
    obtain ⟨r, s, rfl⟩ := hw
    apply (mem_periodPair_lattice_scalePoint_iff z n hn _).mpr
    refine Submodule.mem_span_pair.mpr ⟨r, s * (n : ℤ), ?_⟩
    simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
    rw [mul_assoc, mul_one_div_cancel (Nat.cast_ne_zero.mpr hn.ne'), mul_one]
  obtain ⟨φ, hφ, hmul⟩ :=
    L.exists_mem_rationalHomSet_forall_apply_toPoint_eq_toPoint_mul M
      L.discriminant_ne_zero M.discriminant_ne_zero (n : ℂ) hstable
  have hφmul (w : ℂ) : φ (cmUniformization L w) = cmUniformization M ((n : ℂ) * w) := hmul w
  refine ⟨φ, hφ, ?_, fun w ↦ ?_⟩
  · intro P
    obtain ⟨w, rfl⟩ := cmUniformization_surjective M P
    refine ⟨cmUniformization L (w / (n : ℂ)), ?_⟩
    rw [hφmul, mul_comm, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')]
  · change φ (cmUniformization L w) = (0 : M.weierstrassCurve.toAffine.Point) ↔ _
    exact (Iff.of_eq (congrArg (fun P : M.weierstrassCurve.toAffine.Point ↦ P = 0)
      (hφmul w))).trans ((cmUniformization_eq_zero_iff M _).trans
        (mem_periodPair_lattice_scalePoint_iff z n hn w))

/-- The maximal-order multiplier is an actual rational endomorphism of the
Weierstrass model of the form lattice. -/
theorem PositiveCMForm.exists_omega_rationalHomSet {D : ℕ} (Q : PositiveCMForm D)
    (hd : 0 < D) (hD : D % 24 = 23) (hsq : Squarefree D) :
    let L := PeriodPair.ofTau (Q.point hd)
    ∃ α ∈ rationalHomSet ℂ L.weierstrassCurve L.weierstrassCurve,
      ∀ w : ℂ, α (cmUniformization L w) =
        cmUniformization L (cmComplexEmbedding D QuadraticAlgebra.omega * w) := by
  let L := PeriodPair.ofTau (Q.point hd)
  let I := Q.normalizedFractionalIdeal hd hD hsq
  refine L.exists_mem_rationalHomSet_forall_apply_toPoint_eq_toPoint_mul L
    L.discriminant_ne_zero L.discriminant_ne_zero (cmComplexEmbedding D QuadraticAlgebra.omega) ?_
  intro z hz
  change z ∈ (PeriodPair.ofTau (Q.point hd)).lattice at hz
  change _ ∈ (PeriodPair.ofTau (Q.point hd)).lattice
  rw [periodPair_ofTau_lattice, ← Q.mem_latticeImage_normalizedFractionalIdeal hd hD hsq] at hz ⊢
  obtain ⟨x, hx, rfl⟩ := hz
  refine ⟨(cmOrderOmega D hD hsq) • x, ?_, ?_⟩
  · change (cmOrderOmega D hD hsq) • x ∈
      (I : FractionalIdeal (𝓞 (CMField D))⁰ (CMField D))
    exact (I : FractionalIdeal (𝓞 (CMField D))⁰ (CMField D)).val.smul_mem _ hx
  · change cmComplexEmbedding D ((cmOrderOmega D hD hsq : CMField D) * x) = _
    rw [coe_cmOrderOmega, map_mul]

/-- The chosen cyclic quotient kernel is exactly the subgroup at the specified
eigenvalue of the maximal-order action. -/
theorem PositiveCMForm.exists_rationalLevelQuotient_kernel_eq_eigenspace {D : ℕ}
    (Q : PositiveCMForm D) (hd : 0 < D) (hD : D % 24 = 23)
    (n : ℕ) (hn : 0 < n) (hn24 : n ∣ 24) (hdiv : (n : ℤ) ∣ Q.a)
    (α : (PeriodPair.ofTau (Q.point hd)).weierstrassCurve.toAffine.Point →+
      (PeriodPair.ofTau (Q.point hd)).weierstrassCurve.toAffine.Point)
    (hα : ∀ w : ℂ, α (cmUniformization (PeriodPair.ofTau (Q.point hd)) w) =
      cmUniformization (PeriodPair.ofTau (Q.point hd))
        (cmComplexEmbedding D QuadraticAlgebra.omega * w)) :
    let L := PeriodPair.ofTau (Q.point hd)
    let M := PeriodPair.ofTau (scalePoint n hn (Q.point hd))
    ∃ φ ∈ rationalHomSet ℂ L.weierstrassCurve M.weierstrassCurve,
      Function.Surjective φ ∧ ∀ P, φ P = 0 ↔ n • P = 0 ∧ α P = Q.orderConstant • P := by
  obtain ⟨φ, hφ, hsurj, hker⟩ := exists_levelQuotient_rationalHomSet (Q.point hd) n hn
  let L := PeriodPair.ofTau (Q.point hd)
  refine ⟨φ, hφ, hsurj, fun P ↦ ?_⟩
  obtain ⟨w, rfl⟩ := cmUniformization_surjective L P
  rw [hker, Q.mem_primeKernelSpan_iff hd n hn hdiv (Q.isCoprime_level_middle hD n hn24 hdiv)]
  have hm := Q.embeddedOmega hd hD
  have hz : (cmComplexEmbedding D QuadraticAlgebra.omega * w) - Q.orderConstant • w =
      (Q.a : ℂ) * (Q.point hd : ℂ) * w := by
    rw [hm, zsmul_eq_mul, add_mul, add_sub_cancel_right]
  change _ ↔ n • cmUniformization L w = (0 : L.weierstrassCurve.toAffine.Point) ∧
    α (cmUniformization L w) = Q.orderConstant • cmUniformization L w
  have hα' (w : ℂ) : α (cmUniformization L w) = cmUniformization L
      (cmComplexEmbedding D QuadraticAlgebra.omega * w) := hα w
  refine and_congr ?_ ?_
  · rw [← map_nsmul, cmUniformization_eq_zero_iff L, nsmul_eq_mul]
    change _ ↔ _ ∈ (PeriodPair.ofTau (Q.point hd)).lattice
    rw [periodPair_ofTau_lattice]
  · rw [hα', ← map_zsmul, ← sub_eq_zero, ← map_sub, hz, cmUniformization_eq_zero_iff L]
    change _ ↔ _ ∈ (PeriodPair.ofTau (Q.point hd)).lattice
    rw [periodPair_ofTau_lattice]

end NewmanParity
