module

public import NewmanParity.LevelSixRamifiedResiduePairing
import all NewmanParity.LevelSixRamifiedResiduePairing
import all NewmanParity.LevelSixWeightFourTransport
import all NewmanParity.LevelSixOrbitMap
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.LinearCombination

/-!
# The local residue of the full level-six weight-four differential

The analytic sum is over ordinary moving left cosets. At a zero of one
of those factors, all projective witnesses are used to resolve the residue.
Pairing their normalized raw matrices gives one-half the sum of the
weights `n - r²/e`, with no unramified-point restriction.
-/

public section

open Complex Filter Matrix Topology UpperHalfPlane
open scoped MatrixGroups BigOperators

namespace NewmanParity

private theorem levelSixWeightFourTransport_congr {A B : GL (Fin 2) ℝ}
    (hA : 0 < A.det.val) (hB : 0 < B.det.val) (h : ∀ w : ℍ, A • w = B • w)
    (f : ℍ → ℂ) : levelSixWeightFourTransport A f = levelSixWeightFourTransport B f := by
  funext z
  have he : realMobiusChart A =ᶠ[𝓝 (z : ℂ)] realMobiusChart B := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.coe_im_pos] with w hw
    let y : ℍ := ⟨w, hw⟩
    change realMobiusChart A (y : ℂ) = realMobiusChart B (y : ℂ)
    rw [realMobiusChart_coe hA, realMobiusChart_coe hB, h]
  have hder := ((hasDerivAt_realMobiusChart_det A z).congr_of_eventuallyEq he.symm).unique
    (hasDerivAt_realMobiusChart_det B z)
  have hs := congrArg (fun c : ℂ ↦ c ^ 2) hder
  simp only [div_pow, ← pow_mul] at hs
  simp only [levelSixWeightFourTransport, h, hs]

private theorem levelSixDiagonalWeightFourKernel_coe (n : ℕ) {A : GL (Fin 2) ℝ}
    (hA : 0 < A.det.val) (w : ℍ) :
    levelSixDiagonalWeightFourKernel n A (w : ℂ) =
      ((n : ℂ) * levelSixWeightFourTransport A levelSixWeightFourEta w /
        levelSixWeightFourEta w) *
        (deriv (levelSixAnalyticJ ∘ ofComplex) (w : ℂ) /
          (levelSixAnalyticJ w - levelSixAnalyticJ (A • w))) := by
  unfold levelSixDiagonalWeightFourKernel levelSixDiagonalLogKernel
  rw [realMobiusChart_coe hA]
  simp only [ofComplex_apply, levelSixWeightFourTransport]
  congr 1
  ring

private theorem levelSixWeightFourTransport_left_invariant
    {A B : GL (Fin 2) ℝ} (hA : 0 < A.det.val) (hB : 0 < B.det.val)
    (g : levelSixProjectiveGroup) (h : ∀ w : ℍ, A • w = g.val (B • w)) :
    levelSixWeightFourTransport A levelSixWeightFourEta =
      levelSixWeightFourTransport B levelSixWeightFourEta := by
  obtain ⟨G, hG, hact, hE⟩ := levelSixProjectiveGroup_exists_weightFourMatrix g
  have hGB : 0 < (G * B).det.val := by
    rw [map_mul, Units.val_mul]
    exact mul_pos hG hB
  have he (w : ℍ) : A • w = (G * B) • w := by rw [mul_smul, hact, h]
  rw [levelSixWeightFourTransport_congr hA hGB he, levelSixWeightFourTransport_mul _ _ hB, hE]

private theorem levelSixDiagonalWeightFourKernel_left_invariant (n : ℕ)
    {A D : GL (Fin 2) ℝ} (hA : 0 < A.det.val) (hD : 0 < D.det.val)
    (g : levelSixProjectiveGroup) (h : ∀ w : ℍ, A • w = g.val (D • w)) (w : ℍ) :
    levelSixDiagonalWeightFourKernel n A (w : ℂ) =
      levelSixDiagonalWeightFourKernel n D (w : ℂ) := by
  have hF := levelSixWeightFourTransport_left_invariant hA hD g h
  rw [levelSixDiagonalWeightFourKernel_coe n hA, levelSixDiagonalWeightFourKernel_coe n hD,
    hF, h, levelSixAnalyticJ_invariant g.property]

private theorem analyticAt_levelSixDiagonalWeightFourKernel_of_nonzero (n : ℕ)
    {A : GL (Fin 2) ℝ} (hA : 0 < A.det.val) (z : ℍ)
    (h : levelSixAnalyticJ z - levelSixAnalyticJ (A • z) ≠ 0) :
    AnalyticAt ℂ (levelSixDiagonalWeightFourKernel n A) (z : ℂ) := by
  let J : ℂ → ℂ := levelSixAnalyticJ ∘ ofComplex
  let E : ℂ → ℂ := levelSixWeightFourEta ∘ ofComplex
  let G := realMobiusChart A
  have hz : G z = (A • z : ℍ) := realMobiusChart_coe hA z
  have haE (w : ℍ) : AnalyticAt ℂ E (w : ℂ) :=
    (UpperHalfPlane.mdifferentiable_iff.mp mdifferentiable_levelSixWeightFourEta).analyticAt
      (isOpen_upperHalfPlaneSet.mem_nhds w.coe_im_pos)
  have haJ (w : ℍ) : AnalyticAt ℂ J (w : ℂ) :=
    analyticOnNhd_levelSixAnalyticJ _ w.coe_im_pos
  have hG : AnalyticAt ℂ G (z : ℂ) := analyticAt_realMobiusChart A z
  have hEG : AnalyticAt ℂ (E ∘ G) (z : ℂ) :=
    (show AnalyticAt ℂ E (G z) by rw [hz]; exact haE _).comp hG
  have hJG : AnalyticAt ℂ (J ∘ G) (z : ℂ) :=
    (show AnalyticAt ℂ J (G z) by rw [hz]; exact haJ _).comp hG
  have hE : E (z : ℂ) ≠ 0 := by
    simpa only [E, Function.comp_apply, ofComplex_apply] using levelSixWeightFourEta_ne_zero z
  have hJ : J (z : ℂ) - (J ∘ G) (z : ℂ) ≠ 0 := by
    simpa only [Function.comp_apply, J, hz, ofComplex_apply] using h
  have hden : AnalyticAt ℂ (UpperHalfPlane.denom A) (z : ℂ) :=
    (analyticAt_const.fun_mul analyticAt_id).fun_add analyticAt_const
  have hf : AnalyticAt ℂ (fun w : ℂ ↦
      ((n : ℂ) * (A.det.val : ℂ) ^ 2 * (E ∘ G) w /
        (UpperHalfPlane.denom A w ^ 4 * E w)) * (deriv J w / (J w - (J ∘ G) w))) (z : ℂ) :=
    ((analyticAt_const.fun_mul hEG).fun_div ((hden.fun_pow 4).fun_mul (haE z))
      (mul_ne_zero (pow_ne_zero 4 (denom_ne_zero A z)) hE)).fun_mul
      ((haJ z).deriv.fun_div ((haJ z).fun_sub hJG) hJ)
  apply hf.congr
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.coe_im_pos] with w hw
  let u : ℍ := ⟨w, hw⟩
  change (fun v : ℂ ↦
      ((n : ℂ) * (A.det.val : ℂ) ^ 2 * (E ∘ G) v /
        (UpperHalfPlane.denom A v ^ 4 * E v)) * (deriv J v / (J v - (J ∘ G) v))) (u : ℂ) =
      levelSixDiagonalWeightFourKernel n A (u : ℂ)
  simp only [levelSixDiagonalWeightFourKernel, levelSixDiagonalLogKernel, E, J, G,
    Function.comp_apply, realMobiusChart_coe hA u, ofComplex_apply]

private noncomputable abbrev movingFintype {n : ℕ} (hn : 0 < n) :
    Fintype (LevelSixMovingDeterminantCoset hn) := by
  classical
  let : Finite (LevelSixDeterminantCoset n) := finite_levelSixDeterminantCoset hn
  exact Fintype.ofFinite _

private noncomputable abbrev rawFintype {n : ℕ} (hn : 0 < n) (z : ℍ) :
    Fintype (LevelSixNormalizedTwistedFixed hn z) := by
  classical
  let : Finite (LevelSixNormalizedTwistedFixed hn z) := finite_levelSixNormalizedTwistedFixed hn z
  exact Fintype.ofFinite _

private noncomputable abbrev witnessFintype {n : ℕ} (hn : 0 < n) (z : ℍ)
    (C : LevelSixMovingDeterminantCoset hn) :
    Fintype (LevelSixDiagonalFixedWitness hn (Quotient.out C.val) z) := by
  classical
  let : Finite (LevelSixDiagonalFixedWitness hn (Quotient.out C.val) z) :=
    finite_levelSixDiagonalFixedWitness hn _ z
  exact Fintype.ofFinite _

/-- The actual finite weighted differential, using one representative of
each moving determinant coset, with the positive `J′` sign. -/
noncomputable def levelSixDeterminantWeightFourDifferential {n : ℕ} (hn : 0 < n) (w : ℂ) : ℂ :=
  letI := movingFintype hn
  ∑ C : LevelSixMovingDeterminantCoset hn,
    levelSixDiagonalWeightFourKernel n ((Quotient.out C.val).realMatrix hn) w

private noncomputable def levelSixDeterminantWeightFourSimpleSum {n : ℕ} (hn : 0 < n) (z : ℍ) : ℂ :=
  letI := rawFintype hn z
  ∑ M : LevelSixNormalizedTwistedFixed hn z, M.simpleWeightFourResidue

/-- Twice the total local residue; the single weight of a normalized raw
fixed matrix of trace `r` in branch `e` is `n - r²/e`. -/
noncomputable def levelSixDeterminantWeightFourPairedSum {n : ℕ} (hn : 0 < n) (z : ℍ) : ℂ :=
  letI := rawFintype hn z
  ∑ M : LevelSixNormalizedTwistedFixed hn z,
    ((n : ℂ) - ((M.raw.matrix 0 0 : ℂ) + (M.raw.matrix 1 1 : ℂ)) ^ 2 /
      (levelSixAtkinDegree M.atTwo M.atThree : ℂ))

private theorem two_mul_levelSixDeterminantWeightFourSimpleSum {n : ℕ} (hn : 0 < n) (z : ℍ) :
    2 * levelSixDeterminantWeightFourSimpleSum hn z =
      levelSixDeterminantWeightFourPairedSum hn z := by
  classical
  let : Fintype (LevelSixNormalizedTwistedFixed hn z) := rawFintype hn z
  let e := (LevelSixNormalizedTwistedFixed.positiveAdjugate_involutive (hn := hn) (z := z)).toPerm _
  have he :
      (∑ M : LevelSixNormalizedTwistedFixed hn z, M.positiveAdjugate.simpleWeightFourResidue) =
        ∑ M : LevelSixNormalizedTwistedFixed hn z, M.simpleWeightFourResidue :=
    Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
  unfold levelSixDeterminantWeightFourSimpleSum levelSixDeterminantWeightFourPairedSum
  rw [two_mul]
  change (∑ M : LevelSixNormalizedTwistedFixed hn z, M.simpleWeightFourResidue) +
    (∑ M : LevelSixNormalizedTwistedFixed hn z, M.simpleWeightFourResidue) = _
  calc
    _ = (∑ M : LevelSixNormalizedTwistedFixed hn z, M.simpleWeightFourResidue) +
        (∑ M : LevelSixNormalizedTwistedFixed hn z, M.positiveAdjugate.simpleWeightFourResidue) :=
      congrArg (_ + ·) he.symm
    _ = _ := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun M _ ↦ M.simpleWeightFourResidue_add_positiveAdjugate)

private theorem exists_analyticAt_moving_residue_sum {n : ℕ} (hn : 0 < n) (z : ℍ)
    (C : LevelSixMovingDeterminantCoset hn) :
    let G := Quotient.out C.val
    letI := witnessFintype hn z C
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H (z : ℂ) ∧
      H (z : ℂ) = ∑ g : LevelSixDiagonalFixedWitness hn G z,
        (levelSixFixedRawOfWitness g).simpleWeightFourResidue ∧
      (fun w ↦ (w - (z : ℂ)) * levelSixDiagonalWeightFourKernel n (G.realMatrix hn) w)
        =ᶠ[𝓝[≠] (z : ℂ)] H := by
  classical
  dsimp only
  let G := Quotient.out C.val
  let A := G.realMatrix hn
  let W := LevelSixDiagonalFixedWitness hn G z
  let : Fintype W := witnessFintype hn z C
  have hA : 0 < A.det.val := by
    rw [G.realMatrix_det]
    exact_mod_cast hn
  by_cases hC : levelSixDeterminantDiagonalFactor hn C.val z = 0
  · have hC' : levelSixDeterminantDiagonalFactor hn (Quotient.mk _ G) z = 0 := by
      rwa [Quotient.out_eq C.val]
    obtain ⟨g⟩ := (levelSixDeterminantDiagonalFactor_mk_eq_zero_iff hn G z).mp hC'
    obtain ⟨H, hH, hHz, hloc⟩ := exists_analyticAt_levelSixDiagonalWitness_sumResidues C hC g
    refine ⟨H, hH, hHz, ?_⟩
    apply EventuallyEq.trans _ hloc
    have hw : ∀ᶠ w in 𝓝 (z : ℂ), w ∈ upperHalfPlaneSet :=
      isOpen_upperHalfPlaneSet.mem_nhds z.coe_im_pos
    filter_upwards [hw.filter_mono nhdsWithin_le_nhds] with w hw
    let y : ℍ := ⟨w, hw⟩
    change (w - (z : ℂ)) * levelSixDiagonalWeightFourKernel n A (y : ℂ) =
      (w - (z : ℂ)) * levelSixDiagonalWeightFourKernel n (levelSixFixedRawOfWitness g).realMatrix y
    rw [levelSixDiagonalWeightFourKernel_left_invariant n
      (rawReal_det_pos (levelSixFixedRawOfWitness g)) hA g.val (levelSixFixedRawOfWitness_act g) y]
  · have hC' : levelSixAnalyticJ z - levelSixAnalyticJ (A • z) ≠ 0 :=
      (levelSixDeterminantDiagonalFactor_out hn C.val z) ▸ hC
    have he : IsEmpty W := not_nonempty_iff.mp fun hg ↦ hC (by
      rw [← Quotient.out_eq C.val]
      exact (levelSixDeterminantDiagonalFactor_mk_eq_zero_iff hn G z).mpr hg)
    let : IsEmpty W := he
    refine ⟨fun w ↦ (w - (z : ℂ)) * levelSixDiagonalWeightFourKernel n A w,
      (analyticAt_id.fun_sub analyticAt_const).fun_mul
        (analyticAt_levelSixDiagonalWeightFourKernel_of_nonzero n hA z hC'), ?_, EventuallyEq.rfl⟩
    change (z - (z : ℂ)) * _ = ∑ g : W, _
    simp

private noncomputable def ordinarySigmaEquivRaw {n : ℕ} (hn : 0 < n) (z : ℍ) :
    (Σ C : LevelSixMovingDeterminantCoset hn,
      LevelSixDiagonalFixedWitness hn (Quotient.out C.val) z) ≃
      LevelSixNormalizedTwistedFixed hn z :=
  (show _ ≃ LevelSixVanishingTwistedWitness hn z from
    ⟨fun g ↦ ⟨g.1, g.2.val, g.2.property⟩, fun g ↦ ⟨g.coset, ⟨g.g, g.fixes⟩⟩,
      by rintro ⟨C, g, hg⟩; rfl, by rintro ⟨C, g, hg⟩; rfl⟩).trans
    (levelSixTwistedWitnessEquiv hn z)

/-- At every upper-half-plane point the full differential has at most a
simple pole, and its regularized value is the exact paired raw trace.
The formula uses actual cosets and remains valid at the ramified points. -/
theorem exists_analyticAt_levelSixDeterminantWeightFourDifferential {n : ℕ}
    (hn : 0 < n) (z : ℍ) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H (z : ℂ) ∧
      2 * H (z : ℂ) = levelSixDeterminantWeightFourPairedSum hn z ∧
      (fun w ↦ (w - (z : ℂ)) * levelSixDeterminantWeightFourDifferential hn w)
        =ᶠ[𝓝[≠] (z : ℂ)] H := by
  classical
  let C := LevelSixMovingDeterminantCoset hn
  let W (c : C) := LevelSixDiagonalFixedWitness hn (Quotient.out c.val) z
  let A (c : C) := (Quotient.out c.val).realMatrix hn
  let : Fintype C := movingFintype hn
  let : ∀ c : C, Fintype (W c) := witnessFintype hn z
  let : Fintype (LevelSixNormalizedTwistedFixed hn z) := rawFintype hn z
  choose H hH hzH hwH using exists_analyticAt_moving_residue_sum hn z
  refine ⟨fun w ↦ ∑ c : C, H c w, ?_, ?_, ?_⟩
  · have ha (s : Finset C) : AnalyticAt ℂ (fun w ↦ ∑ c ∈ s, H c w) (z : ℂ) := by
      induction s using Finset.induction_on with
      | empty => simpa only [Finset.sum_empty] using analyticAt_const (v := (0 : ℂ))
      | @insert a s ha hs =>
        simpa only [Finset.sum_insert ha] using (hH a).fun_add hs
    exact ha Finset.univ
  · rw [← two_mul_levelSixDeterminantWeightFourSimpleSum hn z]
    congr 1
    change (∑ c : C, H c z) = ∑ M : LevelSixNormalizedTwistedFixed hn z, M.simpleWeightFourResidue
    calc
      _ = ∑ c : C, ∑ g : W c, (levelSixFixedRawOfWitness g).simpleWeightFourResidue :=
        Finset.sum_congr rfl (fun c _ ↦ hzH c)
      _ = ∑ g : (Σ c : C, W c), (levelSixFixedRawOfWitness g.2).simpleWeightFourResidue :=
        (Fintype.sum_sigma (fun g : (Σ c : C, W c) ↦
          (levelSixFixedRawOfWitness g.2).simpleWeightFourResidue)).symm
      _ = _ := Fintype.sum_equiv (ordinarySigmaEquivRaw hn z) _ _ (fun _ ↦ rfl)
  · have hw : ∀ᶠ w in 𝓝[≠] (z : ℂ), ∀ c : C,
        (w - (z : ℂ)) * levelSixDiagonalWeightFourKernel n (A c) w = H c w :=
      eventually_all.mpr hwH
    filter_upwards [hw] with w h
    change (w - (z : ℂ)) * (∑ c : C, levelSixDiagonalWeightFourKernel n (A c) w) = ∑ c : C, H c w
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun c _ ↦ h c)

end NewmanParity
