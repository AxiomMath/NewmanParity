import NewmanParity.CMGaloisKernels
import NewmanParity.LevelThreeJ
import Theorems.Thm_PeriodPair_jLattice_ofTau
import Theorems.Thm_PeriodPair_exists_mem_primCosetReps_and_jLattice_eq_of_isAddCyclic

/-!
# Galois transport of the marked complex CM targets

The same transported order endomorphism determines every degree dividing six.
Its two possible multipliers give the original or simultaneous opposite
orientation. The target invariants then follow from the actual kernels.
-/

open NumberField UpperHalfPlane WeierstrassCurve
open scoped MatrixGroups PeriodPair

namespace NewmanParity

open P2MW.S_PeriodPair_exists_mem_primCosetReps_and_jLattice_eq_of_isAddCyclic.PeriodPair in
private theorem jLattice_eq_of_mul_mem_iff (L M : PeriodPair) (u : ℂˣ)
    (h : ∀ z : ℂ, (u : ℂ) * z ∈ M.lattice ↔ z ∈ L.lattice) : M.jLattice = L.jLattice := by
  have hlat : M.lattice = (L.scale u).lattice := by
    ext z
    rw [mem_periodPair_scale_iff]
    constructor
    · intro hz
      have he : (u : ℂ) * (z / (u : ℂ)) = z := by rw [mul_comm, div_mul_cancel₀ _ u.ne_zero]
      exact ⟨_, (h _).mp (he.symm ▸ hz), he⟩
    · rintro ⟨w, hw, rfl⟩
      exact (h w).mpr hw
  have hj := jLattice_eq_of_lattice_eq hlat
  rw [hj]
  unfold PeriodPair.jLattice
  rw [discriminant_scale,
    g₂_cubed_scale,
    mul_left_comm (1728 : ℂ), mul_div_mul_left _ _ (inv_ne_zero (pow_ne_zero _ u.ne_zero))]

private theorem mul_mem_lattice_iff_of_jLattice_eq {L M : PeriodPair}
    (h : L.jLattice = M.jLattice) : ∃ u : ℂˣ, ∀ z : ℂ,
      (u : ℂ) * z ∈ M.lattice ↔ z ∈ L.lattice := by
  obtain ⟨u, hu⟩ := exists_scale_lattice_eq_of_jLattice_eq L M h
  refine ⟨u, fun z ↦ ?_⟩
  rw [← hu, mem_periodPair_scale_iff]
  constructor
  · rintro ⟨x, hx, hzx⟩
    exact mul_left_cancel₀ u.ne_zero hzx ▸ hx
  · intro hz
    exact ⟨z, hz, rfl⟩

private theorem orderConstant_opposite_modSix {D : ℕ} (Q R : LevelSixCMForm D)
    (hD : D % 24 = 23) (h : R.orientation = -Q.orientation) :
    ((1 - Q.toPositiveCMForm.orderConstant : ℤ) : ZMod 6) =
      (R.toPositiveCMForm.orderConstant : ZMod 6) := by
  have he : ((-Q.b : ℤ) : ZMod 12) = (R.b : ZMod 12) := by
    push_cast
    exact h.symm
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp he
  apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr
  refine ⟨k, ?_⟩
  have hQ := Q.toPositiveCMForm.two_mul_orderConstant hD
  have hR := R.toPositiveCMForm.two_mul_orderConstant hD
  change R.toPositiveCMForm.b - -Q.toPositiveCMForm.b = 12 * k at hk
  omega

private theorem mem_sub_eigenvalue_iff (L : Submodule ℤ ℂ) (n : ℕ) (z ω : ℂ)
    {m m' : ℤ} (h : (m : ZMod n) = (m' : ZMod n)) (hz : (n : ℂ) * z ∈ L) :
    (ω - (m : ℂ)) * z ∈ L ↔ (ω - (m' : ℂ)) * z ∈ L := by
  obtain ⟨a, ha⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h
  have hb : (m' : ℂ) - (m : ℂ) = (n : ℂ) * (a : ℂ) := by exact_mod_cast ha
  have he : (ω - (m : ℂ)) * z = (ω - (m' : ℂ)) * z + a • ((n : ℂ) * z) := by
    rw [zsmul_eq_mul]
    linear_combination z * hb
  rw [he, L.add_mem_iff_left (L.smul_mem a hz)]

private theorem kernel_lattice_iff_of_orientation {D : ℕ} (R : PositiveCMForm D)
    (hd : 0 < D) (hD : D % 24 = 23) (n : ℕ) (hn : 0 < n) (hn24 : n ∣ 24)
    (hnR : (n : ℤ) ∣ R.a) (m : ℤ) (a : ℂ)
    (hor : (a = cmComplexEmbedding D QuadraticAlgebra.omega ∧
      (m : ZMod n) = (R.orderConstant : ZMod n)) ∨
      (a = 1 - cmComplexEmbedding D QuadraticAlgebra.omega ∧
        ((1 - m : ℤ) : ZMod n) = (R.orderConstant : ZMod n))) (z : ℂ) :
    ((n : ℂ) * z ∈ cmPeriodSpan (R.point hd) ∧
      (a - (m : ℂ)) * z ∈ cmPeriodSpan (R.point hd)) ↔
    z ∈ Submodule.span ℤ {(R.point hd : ℂ), 1 / (n : ℂ)} := by
  rw [R.mem_primeKernelSpan_iff hd n hn hnR (R.isCoprime_level_middle hD n hn24 hnR)]
  refine and_congr_right fun hz ↦ ?_
  have he : cmComplexEmbedding D QuadraticAlgebra.omega - (R.orderConstant : ℂ) =
      (R.a : ℂ) * (R.point hd : ℂ) := by rw [R.embeddedOmega hd hD, add_sub_cancel_right]
  rw [← he]
  rcases hor with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · exact mem_sub_eigenvalue_iff _ n z _ h hz
  · have hh : ((1 - cmComplexEmbedding D QuadraticAlgebra.omega) - (m : ℂ)) * z =
        -((cmComplexEmbedding D QuadraticAlgebra.omega - ((1 - m : ℤ) : ℂ)) * z) := by
      push_cast
      ring
    rw [hh, Submodule.neg_mem_iff]
    exact mem_sub_eigenvalue_iff _ n z _ h hz

private theorem target_jLattice_of_kernel {D : ℕ} (R : PositiveCMForm D)
    (hd : 0 < D) (hD : D % 24 = 23) (n : ℕ) (hn : 0 < n) (hn24 : n ∣ 24)
    (hnR : (n : ℤ) ∣ R.a) (M N : PeriodPair) (m : ℤ) (a : ℂ)
    (hor : (a = cmComplexEmbedding D QuadraticAlgebra.omega ∧
      (m : ZMod n) = (R.orderConstant : ZMod n)) ∨
      (a = 1 - cmComplexEmbedding D QuadraticAlgebra.omega ∧
        ((1 - m : ℤ) : ZMod n) = (R.orderConstant : ZMod n)))
    (hj : M.jLattice = modularJ (R.point hd)) (b : ℂ) (hb : b ≠ 0)
    (hker : ∀ z : ℂ, b * z ∈ N.lattice ↔
      (n : ℂ) * z ∈ M.lattice ∧ (a - (m : ℂ)) * z ∈ M.lattice) :
    N.jLattice = modularJ (scalePoint n hn (R.point hd)) := by
  let L := PeriodPair.ofTau (R.point hd)
  let T := PeriodPair.ofTau (scalePoint n hn (R.point hd))
  have hM : L.jLattice = M.jLattice := (PeriodPair.jLattice_ofTau _).trans hj.symm
  obtain ⟨c, hc⟩ := mul_mem_lattice_iff_of_jLattice_eq hM
  have h' (z : ℂ) : b * ((c : ℂ) * z) ∈ N.lattice ↔ (n : ℂ) * z ∈ T.lattice := by
    rw [hker, mul_left_comm (n : ℂ) (c : ℂ), mul_left_comm (a - (m : ℂ)) (c : ℂ), hc, hc]
    change _ ↔ (n : ℂ) * z ∈ (PeriodPair.ofTau (scalePoint n hn (R.point hd))).lattice
    rw [mem_periodPair_lattice_scalePoint_iff]
    change _ ∈ (PeriodPair.ofTau (R.point hd)).lattice ∧
      _ ∈ (PeriodPair.ofTau (R.point hd)).lattice ↔ _
    rw [periodPair_ofTau_lattice]
    exact kernel_lattice_iff_of_orientation R hd hD n hn hn24 hnR m a hor z
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  let u := Units.mk0 (b * (c : ℂ) / (n : ℂ)) (div_ne_zero (mul_ne_zero hb c.ne_zero) hnC)
  have hu (z : ℂ) : (u : ℂ) * z ∈ N.lattice ↔ z ∈ T.lattice := by
    have he : (u : ℂ) * z = b * ((c : ℂ) * (z / (n : ℂ))) := by
      change (b * (c : ℂ) / (n : ℂ)) * z = _
      ring
    rw [he, h', mul_comm, div_mul_cancel₀ _ hnC]
  exact (jLattice_eq_of_mul_mem_iff T N u hu).trans (PeriodPair.jLattice_ofTau _)

/-- Coefficient conjugation transports the source and all three marked targets
`τ, 2τ, 3τ, 6τ` simultaneously to another actual level-six CM point. The two
possible orientations come from the transported action of the order generator. -/
theorem LevelSixCMForm.exists_galois_image_modularJ_targets {D : ℕ} (Q : LevelSixCMForm D)
    (hd : 0 < D) (hD : D % 24 = 23) (hsq : Squarefree D) (σ : ℂ ≃+* ℂ) :
    ∃ R : LevelSixCMForm D,
      (R.orientation = Q.orientation ∨ R.orientation = -Q.orientation) ∧
      modularJ (R.point hd) = σ (modularJ (Q.point hd)) ∧
      ∀ (n : ℕ) (hn : 0 < n), n ∣ 6 →
        modularJ (scalePoint n hn (R.point hd)) = σ (modularJ (scalePoint n hn (Q.point hd))) := by
  classical
  let P := Q.toPositiveCMForm
  let L := PeriodPair.ofTau (P.point hd)
  obtain ⟨α, hα, hαmul⟩ := P.exists_omega_rationalHomSet hd hD hsq
  obtain ⟨M, e, he, heInv, hM⟩ := exists_uniformized_coefficient_isomorphism σ L
  let e₀ := (affinePointRingEquiv σ L.weierstrassCurve).trans e
  let β := transportPointHom e₀ e₀ α
  have hβ : β ∈ rationalHomSet ℂ M.weierstrassCurve M.weierstrassCurve :=
    transportPointHom_mem_rationalHomSet σ _ _ _ _ e e heInv he α hα
  have hrel : ∀ P₀, β (β P₀) + cmShift D • P₀ = β P₀ := fun P₀ ↦
    transportPointHom_apply_relation e₀ α (cmShift D)
      (cmOmegaPointHom_relation D L α hαmul) P₀
  obtain ⟨a, haMul⟩ := M.exists_forall_apply_toPoint_eq_toPoint_mul_of_mem_rationalHomSet M
    M.discriminant_ne_zero M.discriminant_ne_zero hβ
  have haMul' (z : ℂ) : β (cmUniformization M z) = cmUniformization M (a * z) := haMul z
  let ω := cmComplexEmbedding D QuadraticAlgebra.omega
  have ha : a = ω ∨ a = 1 - ω :=
    cmUniformizedMultiplier_eq_omega_or_one_sub_omega D M β a haMul' hrel
  obtain ⟨A, hA⟩ := exists_cmClassJ_eq_apply_ringEquiv D hD hsq σ (P.idealClass hd hD hsq)
  obtain ⟨B, hB⟩ := surjective_positiveCMForm_idealClass D hd hD hsq A
  change B.idealClass hd hD hsq = A at hB
  have hBj : modularJ (B.point hd) = σ (modularJ (P.point hd)) := by
    rw [← show cmClassJ D (B.idealClass hd hD hsq) = modularJ (B.point hd) from
      B.cmClassJ_idealClass hd hD hsq, hB, hA, P.cmClassJ_idealClass hd hD hsq]
    rfl
  let b := if a = ω then Q.orientation else -Q.orientation
  have hb : b = 1 ∨ b = 5 ∨ b = 7 ∨ b = 11 := by
    by_cases ha₀ : a = ω
    · simpa only [b, ite_eq_left ha₀] using Q.orientation_cases hD
    · simp only [b, ite_eq_right ha₀]
      rcases Q.orientation_cases hD with hb | hb | hb | hb <;> rw [hb] <;> decide
  obtain ⟨R, g, hRg, hor⟩ := B.exists_levelSix_of_orientation hd hD b hb
  let U := R.toPositiveCMForm
  have hRj : modularJ (U.point hd) = σ (modularJ (P.point hd)) := by
    change modularJ (R.toPositiveCMForm.point hd) = _
    rw [hRg, PositiveCMForm.point_slTransform, modularJ_smul, hBj]
  have hRM : M.jLattice = modularJ (U.point hd) := by
    rw [hRj, hM]
    exact congrArg σ (PeriodPair.jLattice_ofTau (P.point hd))
  refine ⟨R, ?_, ?_, fun n hn hn6 ↦ ?_⟩
  · by_cases h : a = ω
    · exact Or.inl (by simpa only [b, ite_eq_left h] using hor)
    · exact Or.inr (by simpa only [b, ite_eq_right h] using hor)
  · simpa only [P, U, LevelSixCMForm.point_toPositiveCMForm] using hRj
  rw [LevelSixCMForm.point_toPositiveCMForm, LevelSixCMForm.point_toPositiveCMForm]
  change modularJ (scalePoint n hn (U.point hd)) = σ (modularJ (scalePoint n hn (P.point hd)))
  have hnP : (n : ℤ) ∣ P.a := (Int.natCast_dvd_natCast.mpr hn6).trans Q.level
  have hnU : (n : ℤ) ∣ U.a := (Int.natCast_dvd_natCast.mpr hn6).trans R.level
  have hn24 : n ∣ 24 := hn6.trans (by decide)
  let S := PeriodPair.ofTau (scalePoint n hn (P.point hd))
  obtain ⟨φ, hφ, hφSurj, hφKer⟩ := P.exists_rationalLevelQuotient_kernel_eq_eigenspace
    hd hD n hn hn24 hnP α hαmul
  let ψ : L.weierstrassCurve.toAffine.Point →+ S.weierstrassCurve.toAffine.Point := φ
  have hψSurj : Function.Surjective ψ := hφSurj
  obtain ⟨N, f, hf, _, hN⟩ := exists_uniformized_coefficient_isomorphism σ S
  let f₀ := (affinePointRingEquiv σ S.weierstrassCurve).trans f
  let φ' := transportPointHom e₀ f₀ ψ
  have hφ' : φ' ∈ rationalHomSet ℂ M.weierstrassCurve N.weierstrassCurve :=
    transportPointHom_mem_rationalHomSet σ _ _ _ _ e f heInv hf ψ hφ
  obtain ⟨v, hv⟩ := M.exists_forall_apply_toPoint_eq_toPoint_mul_of_mem_rationalHomSet N
    M.discriminant_ne_zero N.discriminant_ne_zero hφ'
  have hv' (z : ℂ) : φ' (cmUniformization M z) = cmUniformization N (v * z) := hv z
  have hv0 : v ≠ 0 := by
    intro hv0
    obtain ⟨V₀, hV₀⟩ := f₀.surjective (cmUniformization N (N.ω₁ / 2))
    obtain ⟨P₀, hP₀⟩ := hψSurj V₀
    obtain ⟨z, hz⟩ := cmUniformization_surjective M (e₀ P₀)
    have hcontra : cmUniformization N (N.ω₁ / 2) = 0 := by
      rw [← hV₀, ← hP₀, ← transportPointHom_apply_image e₀ f₀ ψ, ← hz]
      change φ' (cmUniformization M z) = 0
      rw [hv', hv0, zero_mul, map_zero]
    exact N.ω₁_div_two_notMem_lattice ((cmUniformization_eq_zero_iff N _).mp hcontra)
  have hker (z : ℂ) : v * z ∈ N.lattice ↔ (n : ℂ) * z ∈ M.lattice ∧
      (a - (P.orderConstant : ℂ)) * z ∈ M.lattice := by
    rw [← cmUniformization_eq_zero_iff N, ← hv']
    change transportPointHom e₀ f₀ ψ (cmUniformization M z) = 0 ↔ _
    rw [transportPointHom_kernel_eq_eigenspace e₀ f₀ ψ α n P.orderConstant hφKer]
    change n • cmUniformization M z = 0 ∧ β (cmUniformization M z) =
      P.orderConstant • cmUniformization M z ↔ _
    refine and_congr ?_ ?_
    · rw [← map_nsmul, cmUniformization_eq_zero_iff, nsmul_eq_mul]
    · rw [haMul', ← map_zsmul, ← sub_eq_zero, ← map_sub, cmUniformization_eq_zero_iff,
        zsmul_eq_mul, sub_mul]
  have hm : (a = ω ∧ (P.orderConstant : ZMod n) = (U.orderConstant : ZMod n)) ∨
      (a = 1 - ω ∧ ((1 - P.orderConstant : ℤ) : ZMod n) = (U.orderConstant : ZMod n)) := by
    by_cases h : a = ω
    · have heq : R.orientation = Q.orientation := by simpa only [b, ite_eq_left h] using hor
      exact Or.inl ⟨h, by
        simpa only [map_intCast] using congrArg (ZMod.castHom hn6 (ZMod n))
          (Q.orderConstant_modSix_eq_of_orientation hD R heq.symm)⟩
    · have heq : R.orientation = -Q.orientation := by simpa only [b, ite_eq_right h] using hor
      exact Or.inr ⟨ha.resolve_left h, by
        simpa only [map_intCast] using congrArg (ZMod.castHom hn6 (ZMod n))
          (orderConstant_opposite_modSix Q R hD heq)⟩
  have hNj := target_jLattice_of_kernel U hd hD n hn hn24 hnU M N P.orderConstant
    a hm hRM v hv0 hker
  exact hNj.symm.trans (hN.trans (congrArg σ (PeriodPair.jLattice_ofTau _)))

end NewmanParity
