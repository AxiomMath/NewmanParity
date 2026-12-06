module

public import NewmanParity.LevelSixUnitDiagonal
import all NewmanParity.LevelSixUnitDiagonal
import all NewmanParity.LevelSixDiagonalOrder
import all NewmanParity.LevelSixDiagonalMultiplicity
import all NewmanParity.LevelSixOrdinaryFibers
import all NewmanParity.LevelSixOrientedTraces
import all NewmanParity.LevelSixTwistedWitnessCount
import all NewmanParity.LevelSixTwistFixedForms
import all NewmanParity.LevelSixEllipticMatrices
import NewmanParity.LevelSixTopDeterminantTrace
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Fixed points of the ordinary trace-unit determinant correspondence

A zero of an ordinary diagonal factor corresponds to a unique integral
representative fixing the anchored point, once the lower-left entry is
positive. The full *signed* trace then determines the form discriminant.
No primitive-content condition is imposed.
-/

public section

open Complex Filter Matrix Polynomial Set Topology UpperHalfPlane
open scoped BigOperators MatrixGroups Manifold

namespace NewmanParity

/-- The actual shifted ordinary coordinate separates ordinary level-six orbits. -/
theorem levelSixOrdinaryX_eq_iff_gamma0 (z w : ℍ) :
    levelSixOrdinaryX z = levelSixOrdinaryX w ↔
      ∃ γ : CongruenceSubgroup.Gamma0 6, γ.val • z = w := by
  rw [levelSixOrdinaryX, levelSixOrdinaryX, sub_left_inj, levelSixOrdinaryEta_eq_iff_gamma0]

/-- The ordinary coordinate is holomorphic on the upper half-plane. -/
theorem analyticAt_levelSixOrdinaryX (z : ℍ) :
    AnalyticAt ℂ (levelSixOrdinaryX ∘ ofComplex) (z : ℂ) :=
  ((UpperHalfPlane.mdifferentiable_iff.mp mdifferentiable_levelSixOrdinaryEta).analyticOnNhd
    isOpen_upperHalfPlaneSet _ z.coe_im_pos).sub analyticAt_const

private theorem levelSixOrdinaryProjective_properlyDiscontinuous :
    ProperlyDiscontinuousSMul levelSixOrdinaryProjectiveGroup ℍ where
  finite_disjoint_inter_image := by
    intro K L hK hL
    exact (ProperlyDiscontinuousSMul.finite_disjoint_inter_image
      (Γ := levelSixProjectiveGroup) hK hL).preimage (Subgroup.inclusion_injective
        levelSixOrdinaryProjectiveGroup_le).injOn

/-- The actual ordinary coordinate is unramified on the whole upper half-plane:
`Γ₀(6)` acts freely after passing to its projective image. -/
theorem deriv_levelSixOrdinaryX_ne_zero (z : ℍ) :
    deriv (levelSixOrdinaryX ∘ ofComplex) (z : ℂ) ≠ 0 := by
  let : ProperlyDiscontinuousSMul levelSixOrdinaryProjectiveGroup ℍ :=
    levelSixOrdinaryProjective_properlyDiscontinuous
  let : ContinuousConstSMul levelSixOrdinaryProjectiveGroup ℍ :=
    ⟨fun g ↦ continuous_const_smul (Subgroup.inclusion levelSixOrdinaryProjectiveGroup_le g)⟩
  obtain ⟨U, hU, hsep⟩ :=
    ProperlyDiscontinuousSMul.exists_nhds_image_smul_eq_self levelSixOrdinaryProjectiveGroup z
  let V := ((↑) : ℍ → ℂ) '' U
  have hV : V ∈ 𝓝 (z : ℂ) := isOpenEmbedding_coe.isOpenMap.image_mem_nhds hU
  apply deriv_ne_zero_of_locally_injOn (analyticAt_levelSixOrdinaryX z) hV
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ he
  simp only [Function.comp_apply, ofComplex_apply] at he
  obtain ⟨γ, hγ⟩ := (levelSixOrdinaryX_eq_iff_gamma0 x y).mp he
  let g : levelSixOrdinaryProjectiveGroup :=
    ⟨levelSixGammaPerm γ, (mem_levelSixOrdinaryProjectiveGroup_iff _).mpr ⟨γ, rfl⟩⟩
  have hgy : g.val x = y := (levelSixGammaPerm_apply γ x).trans hγ
  have hfix := hsep g ⟨y, ⟨x, hx, hgy⟩, hy⟩
  change levelSixGammaPerm γ z = z at hfix
  rw [show g.val = 1 from levelSixGammaPerm_eq_one_of_fix γ z hfix,
    Equiv.Perm.one_apply] at hgy
  rw [hgy]

/-- Signed integral traces with unit reduction and strictly negative matrix discriminant. -/
@[expose] def LevelSixUnitTraceIndex (n : ℕ) :=
  { r : ℤ // r ^ 2 < 4 * (n : ℤ) ∧ IsUnit (r : ZMod 6) }

/-- The positive opposite of the integral matrix discriminant. -/
def LevelSixUnitTraceIndex.discriminant {n : ℕ} (I : LevelSixUnitTraceIndex n) : ℕ :=
  (4 * (n : ℤ) - I.val ^ 2).toNat

theorem LevelSixUnitTraceIndex.discriminant_eq {n : ℕ} (I : LevelSixUnitTraceIndex n) :
    (I.discriminant : ℤ) = 4 * (n : ℤ) - I.val ^ 2 :=
  Int.toNat_of_nonneg (sub_pos.mpr I.property.1).le

theorem LevelSixUnitTraceIndex.discriminant_pos {n : ℕ} (I : LevelSixUnitTraceIndex n) :
    0 < I.discriminant := by
  have h : (0 : ℤ) < I.discriminant := I.discriminant_eq.symm ▸ sub_pos.mpr I.property.1
  exact_mod_cast h

/-- At determinants divisible by six the trace-unit property selects the split progression. -/
theorem LevelSixUnitTraceIndex.split {n : ℕ} (h6 : 6 ∣ n) (I : LevelSixUnitTraceIndex n) :
    I.discriminant ≡ 23 [MOD 24] := by
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [← Int.cast_natCast, I.discriminant_eq,
    sub_trace_sq_eq_neg_one_zmod24 h6 I.val I.property.2]
  decide

theorem finite_levelSixUnitTraceIndex (n : ℕ) : Finite (LevelSixUnitTraceIndex n) := by
  let T := (4 * (n : ℤ)) + 1
  have ht (I : LevelSixUnitTraceIndex n) : I.val ∈ Set.Icc (-T) T := by
    have h := I.property.1
    have hT : 1 ≤ T := by dsimp [T]; omega
    have hTsq : T ≤ T ^ 2 := by nlinarith [mul_nonneg (by omega : 0 ≤ T) (sub_nonneg.mpr hT)]
    have h' : I.val ^ 2 < T ^ 2 := by dsimp only [T] at hTsq ⊢; omega
    have h'' := sq_lt_sq.mp h'
    rw [abs_of_nonneg (by omega : 0 ≤ T), abs_lt] at h''
    exact ⟨h''.1.le, h''.2.le⟩
  have : Finite (Set.Icc (-T) T : Set ℤ) := Set.finite_Icc _ _
  exact Finite.of_injective (fun I : LevelSixUnitTraceIndex n ↦ (⟨I.val, ht I⟩ : Set.Icc (-T) T))
    (fun _ _ h ↦ Subtype.ext (congrArg (fun x : Set.Icc (-T) T ↦ x.val) h))

/-- All four allowed middle-coefficient classes in a level-six split discriminant. -/
abbrev LevelSixSplitOrientation :=
  { β : ZMod 12 // β = 1 ∨ β = 5 ∨ β = 7 ∨ β = 11 }

/-- Actual ordinary fixed-form orbits with their signed traces and orientations retained. -/
abbrev LevelSixUnitFixedOrbit (n : ℕ) :=
  (I : LevelSixUnitTraceIndex n) × (β : LevelSixSplitOrientation) ×
    LevelSixOrientedCMOrbit I.discriminant_pos β.val

theorem finite_levelSixUnitFixedOrbit (n : ℕ) : Finite (LevelSixUnitFixedOrbit n) := by
  let : Finite (LevelSixUnitTraceIndex n) := finite_levelSixUnitTraceIndex n
  let (I : LevelSixUnitTraceIndex n) (β : LevelSixSplitOrientation) :
      Finite (LevelSixOrientedCMOrbit I.discriminant_pos β.val) :=
    finite_levelSixOrientedCMOrbit I.discriminant_pos β.val
  infer_instance

/-- The actual ordinary coordinate on an ordinary oriented form orbit. -/
@[expose] noncomputable def levelSixOrientedCMOrbitX {d : ℕ} (hd : 0 < d) (β : ZMod 12)
    (Q : LevelSixOrientedCMOrbit hd β) : ℂ :=
  Quotient.lift (fun q : LevelSixOrientedCMForm d β ↦ levelSixOrdinaryX (q.val.point hd))
    (by
      intro q r h
      obtain ⟨g, hg⟩ := (levelSixOrientedCMOrbitRel_iff hd β q r).mp h
      obtain ⟨γ, hγ⟩ := (mem_levelSixOrdinaryProjectiveGroup_iff _).mp g.property
      rw [← hγ, levelSixGammaPerm_apply] at hg
      exact ((levelSixOrdinaryX_eq_iff_gamma0 _ _).mpr ⟨γ, hg⟩).symm) Q

@[simp] theorem levelSixOrientedCMOrbitX_mk {d : ℕ} (hd : 0 < d) (β : ZMod 12)
    (Q : LevelSixOrientedCMForm d β) :
    levelSixOrientedCMOrbitX hd β (Quotient.mk (levelSixOrientedCMOrbitRel hd β) Q) =
      levelSixOrdinaryX (Q.val.point hd) := rfl

/-- Ordinary value attached to a signed trace and oriented fixed orbit. -/
noncomputable def levelSixUnitFixedOrbitValue {n : ℕ} (q : LevelSixUnitFixedOrbit n) : ℂ :=
  levelSixOrientedCMOrbitX q.1.discriminant_pos q.2.1.val q.2.2

/-- A fixed integral matrix in the ordinary trace-unit correspondence, anchored at `z`
and normalized with positive lower-left entry. -/
@[ext] structure LevelSixUnitFixedMatrixAt {n : ℕ} (hn : 0 < n) (z : ℍ) where
  raw : LevelSixDeterminantMatrix n
  lowerLeft_pos : 0 < raw.matrix 1 0
  fixes : raw.realMatrix hn • z = z
  traceUnit : raw.traceUnit

namespace LevelSixUnitFixedMatrixAt

/-- The actual signed trace of a normalized fixed matrix. -/
def index {n : ℕ} {hn : 0 < n} {z : ℍ} (A : LevelSixUnitFixedMatrixAt hn z) :
    LevelSixUnitTraceIndex n := by
  refine ⟨A.raw.matrix 0 0 + A.raw.matrix 1 1, ?_, A.traceUnit⟩
  have hc : (0 : ℝ) < A.raw.matrix 1 0 := by exact_mod_cast A.lowerLeft_pos
  have h : (0 : ℝ) < 4 * (n : ℝ) - ((A.raw.matrix 0 0 : ℝ) + (A.raw.matrix 1 1 : ℝ)) ^ 2 := by
    rw [A.raw.four_det_sub_trace_sq_of_fixed hn z A.fixes]
    positivity
  exact_mod_cast sub_pos.mp h

private def elliptic {n : ℕ} {hn : 0 < n} {z : ℍ} (A : LevelSixUnitFixedMatrixAt hn z) :
    LevelSixEllipticMatrix n A.index.val ((A.raw.matrix 1 1 - A.raw.matrix 0 0 : ℤ) : ZMod 12) :=
  ⟨A.raw.matrix, A.raw.determinant, rfl, A.lowerLeft_pos, A.raw.level, rfl⟩

/-- The actual form determined by the normalized fixed matrix. -/
def form {n : ℕ} {hn : 0 < n} {z : ℍ} (A : LevelSixUnitFixedMatrixAt hn z) :
    LevelSixCMForm A.index.discriminant :=
  (A.elliptic.toOrientedForm A.index.discriminant_eq).val

theorem point_form {n : ℕ} {hn : 0 < n} {z : ℍ} (A : LevelSixUnitFixedMatrixAt hn z) :
    A.form.point A.index.discriminant_pos = z := by
  symm
  apply (A.elliptic.realMatrix_smul_eq_self_iff A.index.discriminant_pos
    A.index.discriminant_eq hn z).mp
  have h : A.elliptic.toDeterminantMatrix = A.raw := LevelSixDeterminantMatrix.ext rfl
  rw [← A.elliptic.toDeterminantMatrix_realMatrix, h]
  exact A.fixes

/-- The associated ordinary orbit of the actual fixed form, with its signed trace. -/
noncomputable def orbit {n : ℕ} {hn : 0 < n} {z : ℍ} (h6 : 6 ∣ n)
    (A : LevelSixUnitFixedMatrixAt hn z) : LevelSixUnitFixedOrbit n :=
  ⟨A.index, ⟨A.form.orientation, A.form.orientation_cases (A.index.split h6)⟩,
    Quotient.mk _ ⟨A.form, rfl⟩⟩

@[simp] theorem orbit_value {n : ℕ} {hn : 0 < n} {z : ℍ} (h6 : 6 ∣ n)
    (A : LevelSixUnitFixedMatrixAt hn z) :
    levelSixUnitFixedOrbitValue (A.orbit h6) = levelSixOrdinaryX z := by
  change levelSixOrdinaryX (A.form.point A.index.discriminant_pos) = _
  rw [A.point_form]

end LevelSixUnitFixedMatrixAt

private def LevelSixUnitFixedMatrixAt.toCoset {n : ℕ} {hn : 0 < n} {z : ℍ}
    (A : LevelSixUnitFixedMatrixAt hn z) : LevelSixUnitDeterminantCoset n :=
  ⟨Quotient.mk _ A.raw, (levelSixDeterminantCosetTraceUnit_mk A.raw).mpr A.traceUnit⟩

private theorem LevelSixUnitFixedMatrixAt.factor_toCoset {n : ℕ} {hn : 0 < n} {z : ℍ}
    (A : LevelSixUnitFixedMatrixAt hn z) (w : ℍ) :
    levelSixUnitDeterminantFactor hn A.toCoset w =
      levelSixOrdinaryX w - levelSixOrdinaryX (A.raw.realMatrix hn • w) := by
  rw [levelSixUnitDeterminantFactor, LevelSixUnitFixedMatrixAt.toCoset,
    levelSixUnitDeterminantValue_mk hn A.raw A.traceUnit]

private theorem exists_fixedUnitMatrix_of_factor_zero {n : ℕ} (hn : 0 < n) (z : ℍ)
    (C : LevelSixUnitDeterminantCoset n) (hz : levelSixUnitDeterminantFactor hn C z = 0) :
    ∃ A : LevelSixUnitFixedMatrixAt hn z, A.toCoset = C := by
  let M := Quotient.out C.val
  have hM : (Quotient.mk _ M : LevelSixDeterminantCoset n) = C.val := Quotient.out_eq C.val
  have hU : M.traceUnit := (levelSixDeterminantCosetTraceUnit_mk M).mp (hM.symm ▸ C.property)
  rw [levelSixUnitDeterminantFactor, levelSixUnitDeterminantValue_out, sub_eq_zero] at hz
  obtain ⟨γ, hγ⟩ := (levelSixOrdinaryX_eq_iff_gamma0 _ _).mp hz.symm
  let D := γ • M
  have hDu : D.traceUnit := (M.traceUnit_smul_iff γ).mpr hU
  have hDz : D.realMatrix hn • z = z := (M.realMatrix_smul_smul hn γ z).trans hγ
  have hrel : MulAction.orbitRel (CongruenceSubgroup.Gamma0 6) (LevelSixDeterminantMatrix n) D M :=
    ⟨γ, rfl⟩
  have hDC : (Quotient.mk _ D : LevelSixDeterminantCoset n) = C.val :=
    (Quotient.sound hrel).trans hM
  have hD₀ : D.matrix 1 0 ≠ 0 := by
    intro hc
    have hs := D.eq_smul_one_of_fixed_of_lowerLeft_eq_zero hn z hDz hc
    have hdiag : D.matrix 1 1 = D.matrix 0 0 := by
      nth_rw 1 [hs]
      simp [Matrix.smul_apply]
    have hnot (t : ZMod 6) : ¬ IsUnit (t + t) := by decide +revert
    apply hnot (D.matrix 0 0 : ZMod 6)
    simpa only [LevelSixDeterminantMatrix.traceUnit, hdiag, Int.cast_add] using hDu
  rcases lt_or_gt_of_ne hD₀ with hDlt | hDgt
  · have hneg : 0 < D.neg.matrix 1 0 := neg_pos.mpr hDlt
    have hnz : D.neg.realMatrix hn • z = z := (D.realMatrix_neg_smul hn z).trans hDz
    have hnu : D.neg.traceUnit := by
      change IsUnit (((-D.matrix 0 0 + -D.matrix 1 1 : ℤ) : ZMod 6))
      rw [← neg_add, Int.cast_neg]
      exact hDu.neg
    exact ⟨⟨D.neg, hneg, hnz, hnu⟩, Subtype.ext (D.neg_coset.trans hDC)⟩
  · exact ⟨⟨D, hDgt, hDz, hDu⟩, Subtype.ext hDC⟩

private def LevelSixUnitFixedMatrixAt.toVanishingCoset {n : ℕ} {hn : 0 < n} {z : ℍ}
    (A : LevelSixUnitFixedMatrixAt hn z) :
    {C : LevelSixUnitDeterminantCoset n // levelSixUnitDeterminantFactor hn C z = 0} :=
  ⟨A.toCoset, by rw [A.factor_toCoset, A.fixes, sub_self]⟩

/-- The vanishing ordinary left cosets at a point correspond exactly to the
normalized fixed matrices at that point. The quotient is by ordinary left
multiplication; trace is taken only after positive lower-left normalization. -/
noncomputable def levelSixUnitFixedMatrixEquivVanishingCoset {n : ℕ} (hn : 0 < n) (z : ℍ) :
    LevelSixUnitFixedMatrixAt hn z ≃
      { C : LevelSixUnitDeterminantCoset n // levelSixUnitDeterminantFactor hn C z = 0 } :=
  Equiv.ofBijective LevelSixUnitFixedMatrixAt.toVanishingCoset (by
    constructor
    · intro A B h
      apply LevelSixUnitFixedMatrixAt.ext
      exact A.raw.eq_of_fixed_of_coset_eq hn B.raw z A.fixes B.fixes
        A.lowerLeft_pos B.lowerLeft_pos (congrArg (fun C ↦ C.val.val) h)
    · rintro ⟨C, hC⟩
      obtain ⟨A, hA⟩ := exists_fixedUnitMatrix_of_factor_zero hn z C hC
      exact ⟨A, Subtype.ext hA⟩)

private theorem LevelSixUnitFixedMatrixAt.orbit_eq_of_index_eq_of_point_eq {n : ℕ}
    {hn : 0 < n} {z : ℍ} (h6 : 6 ∣ n) (A : LevelSixUnitFixedMatrixAt hn z)
    (I : LevelSixUnitTraceIndex n) (β : LevelSixSplitOrientation)
    (Q : LevelSixOrientedCMForm I.discriminant β.val) (hi : A.index = I)
    (hz : Q.val.point I.discriminant_pos = z) : A.orbit h6 = ⟨I, β, Quotient.mk _ Q⟩ := by
  subst I
  have hQ : A.form = Q.val := LevelSixCMForm.point_injective A.index.discriminant_pos
    (A.point_form.trans hz.symm)
  have hβ : (⟨A.form.orientation, A.form.orientation_cases (A.index.split h6)⟩ :
      LevelSixSplitOrientation) = β :=
    Subtype.ext ((congrArg LevelSixCMForm.orientation hQ).trans Q.property)
  change (⟨A.index, ⟨A.form.orientation, A.form.orientation_cases (A.index.split h6)⟩,
    Quotient.mk _ ⟨A.form, rfl⟩⟩ : LevelSixUnitFixedOrbit n) = _
  apply congrArg (Sigma.mk A.index)
  apply Sigma.ext hβ
  cases β with
  | mk b hb =>
    have he : A.form.orientation = b := congrArg Subtype.val hβ
    subst b
    exact heq_of_eq (congrArg (Quotient.mk _) (Subtype.ext hQ))

private theorem LevelSixUnitFixedMatrixAt.orbit_injective {n : ℕ} {hn : 0 < n} {z : ℍ}
    (h6 : 6 ∣ n) : Function.Injective (LevelSixUnitFixedMatrixAt.orbit (hn := hn) (z := z) h6) := by
  intro A B he
  have hI : A.index = B.index := congrArg Sigma.fst he
  have ht := congrArg Subtype.val hI
  change A.raw.matrix 0 0 + A.raw.matrix 1 1 = B.raw.matrix 0 0 + B.raw.matrix 1 1 at ht
  have hcoeff (f : (d : ℕ) → LevelSixCMForm d → ℤ) :
      f A.index.discriminant A.form = f B.index.discriminant B.form := by
    have haux (I J : LevelSixUnitTraceIndex n) (Q : LevelSixCMForm I.discriminant)
        (R : LevelSixCMForm J.discriminant) (h : I = J)
        (hpt : Q.point I.discriminant_pos = R.point J.discriminant_pos) :
        f I.discriminant Q = f J.discriminant R := by
      subst J
      exact congrArg (f I.discriminant) (LevelSixCMForm.point_injective I.discriminant_pos hpt)
    exact haux A.index B.index A.form B.form hI (A.point_form.trans B.point_form.symm)
  have ha := hcoeff (fun _ q ↦ q.a)
  have hb := hcoeff (fun _ q ↦ q.b)
  have hc := hcoeff (fun _ q ↦ q.c)
  change A.raw.matrix 1 0 = B.raw.matrix 1 0 at ha
  change A.raw.matrix 1 1 - A.raw.matrix 0 0 = B.raw.matrix 1 1 - B.raw.matrix 0 0 at hb
  change -A.raw.matrix 0 1 = -B.raw.matrix 0 1 at hc
  apply LevelSixUnitFixedMatrixAt.ext
  apply LevelSixDeterminantMatrix.ext
  ext i j
  fin_cases i <;> fin_cases j
  · change A.raw.matrix 0 0 = B.raw.matrix 0 0
    omega
  · change A.raw.matrix 0 1 = B.raw.matrix 0 1
    omega
  · exact ha
  · change A.raw.matrix 1 1 = B.raw.matrix 1 1
    omega

private theorem LevelSixUnitFixedMatrixAt.exists_orbit_eq {n : ℕ} (hn : 0 < n) (z : ℍ)
    (h6 : 6 ∣ n) (q : LevelSixUnitFixedOrbit n)
    (hq : levelSixUnitFixedOrbitValue q = levelSixOrdinaryX z) :
    ∃ A : LevelSixUnitFixedMatrixAt hn z, A.orbit h6 = q := by
  obtain ⟨I, β, u⟩ := q
  let Q := Quotient.out u
  have hQ : levelSixOrdinaryX (Q.val.point I.discriminant_pos) = levelSixOrdinaryX z := by
    rw [← levelSixOrientedCMOrbitX_mk I.discriminant_pos β.val Q, Quotient.out_eq u]
    exact hq
  obtain ⟨γ, hγ⟩ := (levelSixOrdinaryX_eq_iff_gamma0 _ _).mp hQ
  let R : LevelSixOrientedCMForm I.discriminant β.val :=
    ⟨Q.val.gammaTransform I.discriminant_pos γ,
      (Q.val.orientation_gammaTransform I.discriminant_pos γ).trans Q.property⟩
  have hR : R.val.point I.discriminant_pos = z :=
    (Q.val.point_gammaTransform I.discriminant_pos γ).trans hγ
  let E := LevelSixEllipticMatrix.ofOrientedForm I.discriminant_eq R
  have hER : E.toOrientedForm I.discriminant_eq = R :=
    (levelSixEllipticMatrixEquiv I.discriminant_eq).apply_symm_apply R
  have hE : E.toDeterminantMatrix.realMatrix hn • z = z := by
    rw [E.toDeterminantMatrix_realMatrix, E.realMatrix_smul_eq_self_iff I.discriminant_pos
      I.discriminant_eq, hER, hR]
  have hEt : E.toDeterminantMatrix.traceUnit := by
    change IsUnit (((E.matrix 0 0 + E.matrix 1 1 : ℤ) : ZMod 6))
    rw [E.trace]
    exact I.property.2
  let A : LevelSixUnitFixedMatrixAt hn z := ⟨E.toDeterminantMatrix, E.lowerLeft_pos, hE, hEt⟩
  have hi : A.index = I := Subtype.ext E.trace
  refine ⟨A, (A.orbit_eq_of_index_eq_of_point_eq h6 I β R hi hR).trans ?_⟩
  apply congrArg (fun v : LevelSixOrientedCMOrbit I.discriminant_pos β.val ↦
    (⟨I, β, v⟩ : LevelSixUnitFixedOrbit n))
  rw [← Quotient.out_eq u]
  apply Quotient.sound
  apply (levelSixOrientedCMOrbitRel_iff _ _ _ _).mpr
  refine ⟨⟨levelSixGammaPerm γ, (mem_levelSixOrdinaryProjectiveGroup_iff _).mpr ⟨γ, rfl⟩⟩, ?_⟩
  change levelSixGammaPerm γ (Q.val.point I.discriminant_pos) = R.val.point I.discriminant_pos
  rw [levelSixGammaPerm_apply, hγ, hR]

/-- Normalized fixed matrices above an anchored point enumerate exactly the
signed ordinary oriented orbits having that point's ordinary coordinate. -/
noncomputable def levelSixUnitFixedMatrixEquivOrbitFiber {n : ℕ} (hn : 0 < n) (h6 : 6 ∣ n) (z : ℍ) :
    LevelSixUnitFixedMatrixAt hn z ≃
      { q : LevelSixUnitFixedOrbit n // levelSixUnitFixedOrbitValue q = levelSixOrdinaryX z } :=
  Equiv.ofBijective (fun A ↦ ⟨A.orbit h6, A.orbit_value h6⟩) (by
    constructor
    · intro A B h
      exact LevelSixUnitFixedMatrixAt.orbit_injective h6 (congrArg Subtype.val h)
    · rintro ⟨q, hq⟩
      obtain ⟨A, hA⟩ := LevelSixUnitFixedMatrixAt.exists_orbit_eq hn z h6 q hq
      exact ⟨A, Subtype.ext hA⟩)

/-- The vanishing left cosets, with multiplicity, are counted by the actual
fixed-form orbits with their signed traces and all four orientations. -/
noncomputable def levelSixUnitVanishingCosetEquivOrbitFiber {n : ℕ}
    (hn : 0 < n) (h6 : 6 ∣ n) (z : ℍ) :
    { C : LevelSixUnitDeterminantCoset n // levelSixUnitDeterminantFactor hn C z = 0 } ≃
      { q : LevelSixUnitFixedOrbit n // levelSixUnitFixedOrbitValue q = levelSixOrdinaryX z } :=
  (levelSixUnitFixedMatrixEquivVanishingCoset hn z).symm.trans
    (levelSixUnitFixedMatrixEquivOrbitFiber hn h6 z)

/-- Every ordinary unit-trace diagonal factor is analytic on the upper half-plane. -/
theorem analyticAt_levelSixUnitDeterminantFactor {n : ℕ} (hn : 0 < n)
    (C : LevelSixUnitDeterminantCoset n) (z : ℍ) :
    AnalyticAt ℂ (levelSixUnitDeterminantFactor hn C ∘ ofComplex) (z : ℂ) := by
  let A := Quotient.out C.val
  let M := A.realMatrix hn
  let X := levelSixOrdinaryX ∘ ofComplex
  have hM : 0 < M.det.val := by
    change 0 < (A.realMatrix hn).det.val
    rw [A.realMatrix_det]
    exact_mod_cast hn
  have hMz : realMobiusChart M (z : ℂ) = (M • z : ℍ) := realMobiusChart_coe hM z
  have hX' : AnalyticAt ℂ X (realMobiusChart M (z : ℂ)) :=
    hMz.symm ▸ analyticAt_levelSixOrdinaryX (M • z)
  apply ((analyticAt_levelSixOrdinaryX z).sub
    (hX'.comp (analyticAt_realMobiusChart M z))).congr
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.coe_im_pos] with w hw
  let τ : ℍ := ⟨w, hw⟩
  change X (τ : ℂ) - X (realMobiusChart M (τ : ℂ)) =
    (levelSixUnitDeterminantFactor hn C ∘ ofComplex) (τ : ℂ)
  rw [realMobiusChart_coe hM τ]
  simp only [X, Function.comp_apply, ofComplex_apply, levelSixUnitDeterminantFactor,
    levelSixUnitDeterminantValue_out]
  rfl

private theorem LevelSixUnitFixedMatrixAt.hasDerivAt_factor {n : ℕ} {hn : 0 < n} {z : ℍ}
    (A : LevelSixUnitFixedMatrixAt hn z) :
    HasDerivAt (levelSixUnitDeterminantFactor hn A.toCoset ∘ ofComplex)
      (deriv (levelSixOrdinaryX ∘ ofComplex) (z : ℂ) *
        (1 - (n : ℂ) / ((A.raw.matrix 1 0 : ℂ) * (z : ℂ) + (A.raw.matrix 1 1 : ℂ)) ^ 2))
      (z : ℂ) := by
  let X := levelSixOrdinaryX ∘ ofComplex
  let E := A.elliptic
  let D := (n : ℂ) / ((A.raw.matrix 1 0 : ℂ) * (z : ℂ) + (A.raw.matrix 1 1 : ℂ)) ^ 2
  have he : E.toDeterminantMatrix = A.raw := LevelSixDeterminantMatrix.ext rfl
  have hreal : E.realMatrix hn = A.raw.realMatrix hn := by
    rw [← E.toDeterminantMatrix_realMatrix, he]
  have hx : HasDerivAt X (deriv X (z : ℂ)) (z : ℂ) :=
    (analyticAt_levelSixOrdinaryX z).differentiableAt.hasDerivAt
  have hEz : E.complexMobius (z : ℂ) = (z : ℂ) := by
    rw [E.complexMobius_eq_smul hn, hreal, A.fixes]
  have hx' : HasDerivAt X (deriv X (z : ℂ)) (E.complexMobius (z : ℂ)) := hEz.symm ▸ hx
  have hz := hx.sub (hx'.comp (z : ℂ) (E.hasDerivAt_complexMobius z))
  change HasDerivAt _ (deriv X (z : ℂ) - deriv X (z : ℂ) * D) _ at hz
  rw [← mul_one_sub] at hz
  apply hz.congr_of_eventuallyEq
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.coe_im_pos] with w hw
  let τ : ℍ := ⟨w, hw⟩
  change (levelSixUnitDeterminantFactor hn A.toCoset ∘ ofComplex) (τ : ℂ) =
    X (τ : ℂ) - X (E.complexMobius (τ : ℂ))
  rw [E.complexMobius_eq_smul hn, hreal]
  simp only [X, Function.comp_apply, ofComplex_apply, A.factor_toCoset]

/-- Each individual ordinary unit-trace factor has a simple zero whenever it vanishes. -/
theorem analyticOrderAt_levelSixUnitDeterminantFactor_of_zero {n : ℕ} (hn : 0 < n)
    (C : LevelSixUnitDeterminantCoset n) (z : ℍ) (hz : levelSixUnitDeterminantFactor hn C z = 0) :
    analyticOrderAt (levelSixUnitDeterminantFactor hn C ∘ ofComplex) (z : ℂ) = 1 := by
  obtain ⟨A, hA⟩ := exists_fixedUnitMatrix_of_factor_zero hn z C hz
  have h := analyticAt_levelSixUnitDeterminantFactor hn C z
  apply h.analyticOrderAt_eq_one_of_zero_deriv_ne_zero
  · simpa only [Function.comp_apply, ofComplex_apply] using hz
  · rw [← hA, A.hasDerivAt_factor.deriv]
    exact mul_ne_zero (deriv_levelSixOrdinaryX_ne_zero z)
      (sub_ne_zero.mpr (A.elliptic.mobius_deriv_ne_one hn z).symm)

/-- Local analytic multiplicity of the ordinary product is the number of vanishing cosets. -/
theorem analyticOrderAt_levelSixUnitDeterminantProduct {n : ℕ} (hn : 0 < n) (z : ℍ) :
    analyticOrderAt (levelSixUnitDeterminantProduct hn ∘ ofComplex) (z : ℂ) =
      (Nat.card {C : LevelSixUnitDeterminantCoset n //
        levelSixUnitDeterminantFactor hn C z = 0} : ℕ∞) := by
  classical
  let : Finite (LevelSixUnitDeterminantCoset n) := finite_levelSixUnitDeterminantCoset hn
  let : Fintype (LevelSixUnitDeterminantCoset n) := Fintype.ofFinite _
  let f (C : LevelSixUnitDeterminantCoset n) := levelSixUnitDeterminantFactor hn C ∘ ofComplex
  let p (C : LevelSixUnitDeterminantCoset n) := levelSixUnitDeterminantFactor hn C z = 0
  change analyticOrderAt (fun w ↦ ∏ C, f C w) (z : ℂ) = (Nat.card (Subtype p) : ℕ∞)
  rw [(analyticAt_finset_prod_and_order Finset.univ f (z : ℂ) (fun C _ ↦
    analyticAt_levelSixUnitDeterminantFactor hn C z)).2]
  have hpt (C : LevelSixUnitDeterminantCoset n) :
      analyticOrderAt (f C) (z : ℂ) = if p C then 1 else 0 := by
    by_cases hz : p C
    · rw [ite_eq_left hz]
      exact analyticOrderAt_levelSixUnitDeterminantFactor_of_zero hn C z hz
    · rw [ite_eq_right hz, analyticOrderAt_eq_zero]
      exact Or.inr (by simpa only [f, Function.comp_apply, ofComplex_apply] using hz)
  simp only [hpt, Finset.sum_boole]
  congr 1
  rw [Nat.card_eq_fintype_card]
  exact (Fintype.card_of_subtype _ (fun C ↦ by simp [p])).symm

/-- At a point of the ordinary image, a polynomial representing the actual
product has root multiplicity equal to the number of signed oriented fixed
orbits at the coordinate. -/
theorem rootMultiplicity_levelSixUnitDeterminantPolynomial {n : ℕ}
    (hn : 0 < n) (h6 : 6 ∣ n) (P : Polynomial ℂ)
    (hP : ∀ z : ℍ, P.eval (levelSixOrdinaryX z) = levelSixUnitDeterminantProduct hn z)
    (z : ℍ) : P.rootMultiplicity (levelSixOrdinaryX z) =
      Nat.card {q : LevelSixUnitFixedOrbit n // levelSixUnitFixedOrbitValue q = levelSixOrdinaryX z} := by
  let X := levelSixOrdinaryX ∘ ofComplex
  have hX : AnalyticAt ℂ X (z : ℂ) := analyticAt_levelSixOrdinaryX z
  have hX₁ : analyticOrderAt (fun w ↦ X w - X (z : ℂ)) (z : ℂ) = 1 := by
    apply (hX.sub analyticAt_const).analyticOrderAt_eq_one_of_zero_deriv_ne_zero
    · exact sub_self _
    · change deriv (fun w : ℂ ↦ X w - X (z : ℂ)) (z : ℂ) ≠ 0
      rw [(hX.differentiableAt.hasDerivAt.sub_const (X (z : ℂ))).deriv]
      exact deriv_levelSixOrdinaryX_ne_zero z
  have hProd := analyticOrderAt_levelSixUnitDeterminantProduct hn z
  have hE : levelSixUnitDeterminantProduct hn ∘ ofComplex = P.eval ∘ X :=
    funext fun w ↦ (hP (ofComplex w)).symm
  have hP₀ : P ≠ 0 := by
    intro hz
    have he : (P.eval ∘ X) =ᶠ[𝓝 (z : ℂ)] 0 :=
      Filter.Eventually.of_forall (fun w ↦ by simp [hz])
    rw [hE, analyticOrderAt_eq_top.mpr he] at hProd
    exact ENat.natCast_ne_top _ hProd.symm
  rw [hE, (AnalyticOnNhd.eval_polynomial P (X (z : ℂ)) trivial).analyticOrderAt_comp hX,
    hX₁, mul_one, analyticOrderAt_polynomial_eval_eq_rootMultiplicity hP₀] at hProd
  rw [ENat.natCast_inj] at hProd
  simpa only [X, Function.comp_apply, ofComplex_apply,
    Nat.card_congr (levelSixUnitVanishingCosetEquivOrbitFiber hn h6 z)] using hProd

end NewmanParity
