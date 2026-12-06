module

public import NewmanParity.LevelSixFixedMobius
public import NewmanParity.LevelSixDiagonalMultiplicity
import all NewmanParity.LevelSixHauptmodulFibers
import all NewmanParity.LevelSixOrbitMap
import all NewmanParity.LevelSixDiagonalOrder
import all NewmanParity.LevelSixDeterminantDiagonal
import all NewmanParity.LevelSixTwistFixedForms
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Local multiplicities at nonsplit and ramified points

Every root of unity of degree the local Hauptmodul order occurs as the
derivative of an actual stabilizer action. This follows from local power
coordinates and separation of orbits. A vanishing moving factor cannot
have such a multiplier: the fixed action would agree everywhere with a
projective symmetry and the factor would not be moving.
-/

public section

open Filter Complex UpperHalfPlane Set Topology Matrix
open scoped MatrixGroups BigOperators ComplexConjugate

namespace NewmanParity

private theorem levelSixAnalyticJ_not_eventually_const (z : ℍ) :
    ¬ ∀ᶠ w : ℂ in 𝓝 (z : ℂ), (levelSixAnalyticJ ∘ ofComplex) w = levelSixAnalyticJ z := by
  intro h
  let S : Set ℍ := {w | levelSixAnalyticJ w = levelSixAnalyticJ z}
  have hS : S ∈ 𝓝 z := by
    filter_upwards [continuous_coe.continuousAt.tendsto.eventually h] with w hw
    change levelSixAnalyticJ w = levelSixAnalyticJ z
    simpa only [Function.comp_apply, ofComplex_apply] using hw
  have hJ := isOpenMap_levelSixAnalyticJ.image_mem_nhds hS
  have he : levelSixAnalyticJ '' S ⊆ {levelSixAnalyticJ z} := by
    rintro _ ⟨w, hw, rfl⟩
    exact hw
  have hs : ∀ᶠ w in 𝓝 (levelSixAnalyticJ z), w = levelSixAnalyticJ z :=
    mem_of_superset hJ he
  obtain ⟨w, h, hn⟩ := ((hs.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : ∀ᶠ w in 𝓝[≠] (levelSixAnalyticJ z), w ≠ levelSixAnalyticJ z)).exists
  exact hn h

/-- The actual local order of the level-six Hauptmodul is positive and finite. -/
theorem exists_pos_order_levelSixAnalyticJ (z : ℍ) :
    ∃ m : ℕ, 0 < m ∧ analyticOrderAt (fun w : ℂ ↦ levelSixAnalyticJ (ofComplex w) -
      levelSixAnalyticJ z) (z : ℂ) = m := by
  obtain ⟨m, _, _, hm, _, _, _, _, ho, _⟩ := exists_analytic_power_coordinate
    (analyticOnNhd_levelSixAnalyticJ (z : ℂ) z.coe_im_pos) (by
      simpa only [Function.comp_apply, ofComplex_apply] using
        levelSixAnalyticJ_not_eventually_const z)
  exact ⟨m, hm, by simpa only [Function.comp_apply, ofComplex_apply] using ho⟩

/-- A root of unity of the local Hauptmodul order is attained by the
multiplier of an actual projective symmetry fixing the point. -/
theorem exists_stabilizer_realMatrix_of_pow_eq_one (z : ℍ) {m : ℕ}
    (hm : analyticOrderAt (fun w : ℂ ↦ levelSixAnalyticJ (ofComplex w) - levelSixAnalyticJ z)
      (z : ℂ) = m) {ρ : ℂ} (hρ : ρ ^ m = 1) :
    ∃ (g : levelSixProjectiveGroup) (A : GL (Fin 2) ℝ), 0 < A.det.val ∧
      (∀ w : ℍ, A • w = g.val w) ∧ A • z = z ∧ fixedMobiusMultiplier A z = ρ := by
  classical
  let J : ℂ → ℂ := levelSixAnalyticJ ∘ ofComplex
  have hJ : AnalyticAt ℂ J (z : ℂ) := analyticOnNhd_levelSixAnalyticJ _ z.coe_im_pos
  have hnc : ¬ ∀ᶠ w : ℂ in 𝓝 (z : ℂ), J w = J (z : ℂ) := by
    simpa only [J, Function.comp_apply, ofComplex_apply] using
      levelSixAnalyticJ_not_eventually_const z
  obtain ⟨r, C, u, _, _, hu₀, hu, huD, ho, hEq⟩ := exists_analytic_power_coordinate hJ hnc
  have hr : r = m := by
    apply ENat.natCast_inj.mp
    rw [← ho]
    simpa only [J, Function.comp_apply, ofComplex_apply] using hm
  subst r
  obtain ⟨U, hU, hsep⟩ :=
    ProperlyDiscontinuousSMul.exists_nhds_image_smul_eq_self levelSixProjectiveGroup z
  let V := (((↑) : ℍ → ℂ) '' U) ∩ {w | J w - J (z : ℂ) = C * u w ^ m}
  have hV : V ∈ 𝓝 (z : ℂ) := inter_mem (isOpenEmbedding_coe.isOpenMap.image_mem_nhds hU) hEq
  let S := MulAction.stabilizer levelSixProjectiveGroup z
  have hS : (S : Set levelSixProjectiveGroup).Finite :=
    ProperlyDiscontinuousSMul.finite_stabilizer z
  let : Finite S := hS.to_subtype
  choose A hA hAg using fun g : S ↦ levelSixProjectiveGroup_exists_realMatrix g.val
  have hz (g : S) : A g • z = z := (hAg g z).trans g.property
  by_contra! hn
  have hne (g : S) : fixedMobiusMultiplier (A g) z ≠ ρ :=
    fun he ↦ hn g.val (A g) (hA g) (hAg g) (hz g) he
  have hbad (g : S) : ∀ᶠ w : ℂ in 𝓝[≠] (z : ℂ),
      u (realMobiusChart (A g) w) ≠ ρ * u w := by
    have hg := hasDerivAt_realMobiusChart_fixed (A g) (hA g) z (hz g)
    have hG : realMobiusChart (A g) (z : ℂ) = (z : ℂ) := by
      rw [realMobiusChart_coe (hA g), hz g]
    have hU' : HasDerivAt u 1 (realMobiusChart (A g) (z : ℂ)) := hG.symm ▸ huD
    have hd := (hU'.comp (z : ℂ) hg).sub (huD.const_mul ρ)
    simp only [one_mul, mul_one] at hd
    refine (hd.eventually_ne (sub_ne_zero.mpr (hne g)) (c := (0 : ℂ))).mono ?_
    intro w hw he
    exact hw (sub_eq_zero.mpr he)
  have huS : HasStrictDerivAt u 1 (z : ℂ) := huD.deriv ▸ hu.hasStrictDerivAt
  have huE := huS.hasStrictFDerivAt_equiv one_ne_zero
  have hUV : u '' V ∈ 𝓝 (0 : ℂ) := by
    rw [← hu₀, ← huE.map_nhds_eq_of_equiv]
    exact image_mem_map hV
  have hmul : Tendsto (fun w ↦ ρ * u w) (𝓝 (z : ℂ)) (𝓝 0) := by
    have ht := ((show ContinuousAt (fun _ : ℂ ↦ ρ) (z : ℂ) from continuousAt_const).mul
      hu.continuousAt).tendsto
    change Tendsto (fun w ↦ ρ * u w) (𝓝 (z : ℂ)) (𝓝 (ρ * u (z : ℂ))) at ht
    simpa only [hu₀, mul_zero] using ht
  have he : ∀ᶠ w in 𝓝 (z : ℂ), ρ * u w ∈ u '' V := hmul.eventually hUV
  obtain ⟨x, ⟨hx, hxim⟩, hno⟩ := (((show ∀ᶠ w in 𝓝 (z : ℂ), w ∈ V from hV).and he).filter_mono
    nhdsWithin_le_nhds |>.and (eventually_all.mpr hbad)).exists
  obtain ⟨y, hy, hyu⟩ := hxim
  have hxy : J x = J y := by
    have hx' := hx.2
    have hy' := hy.2
    change J x - J (z : ℂ) = _ at hx'
    change J y - J (z : ℂ) = _ at hy'
    rw [hyu, mul_pow, hρ, one_mul] at hy'
    exact sub_left_inj.mp (hx'.trans hy'.symm)
  obtain ⟨x', hx'U, rfl⟩ := hx.1
  obtain ⟨y', hy'U, rfl⟩ := hy.1
  have hxy' : levelSixAnalyticJ x' = levelSixAnalyticJ y' := by
    simpa only [J, Function.comp_apply, ofComplex_apply] using hxy
  obtain ⟨g, hg⟩ := (levelSixAnalyticJ_eq_iff_projective x' y').mp hxy'
  have hgz : g • z = z := hsep g ⟨y', ⟨x', hx'U, hg⟩, hy'U⟩
  let G : S := ⟨g, hgz⟩
  apply hno G
  rw [realMobiusChart_coe (hA G), hAg G x']
  change u (g.val x' : ℂ) = ρ * u (x' : ℂ)
  rw [hg, hyu]

private theorem analyticOrderAt_fixed_factor_of_pow_ne_one {A : GL (Fin 2) ℝ}
    (hA : 0 < A.det.val) (z : ℍ) (hz : A • z = z) {m : ℕ}
    (hm : analyticOrderAt (fun w : ℂ ↦ levelSixAnalyticJ (ofComplex w) - levelSixAnalyticJ z)
      (z : ℂ) = m) (hpow : fixedMobiusMultiplier A z ^ m ≠ 1) :
    analyticOrderAt (fun w : ℂ ↦ levelSixAnalyticJ (ofComplex w) -
      levelSixAnalyticJ (A • ofComplex w)) (z : ℂ) = m := by
  let x : ℂ := z
  let J : ℂ → ℂ := levelSixAnalyticJ ∘ ofComplex
  let F : ℂ → ℂ := fun w ↦ J w - levelSixAnalyticJ z
  let G := realMobiusChart A
  have hJ : AnalyticAt ℂ J x := analyticOnNhd_levelSixAnalyticJ x z.coe_im_pos
  have hG : AnalyticAt ℂ G x := analyticAt_realMobiusChart A z
  have hGz : G x = x := by
    dsimp only [G, x]
    rw [realMobiusChart_coe hA, hz]
  have hF : AnalyticAt ℂ F x := hJ.fun_sub analyticAt_const
  obtain ⟨U, hU, hU₀, he⟩ := (hF.analyticOrderAt_eq_natCast).mp hm
  have hGF : AnalyticAt ℂ (F ∘ G) x := (show AnalyticAt ℂ F (G x) by rwa [hGz]).comp hG
  have hAU : AnalyticAt ℂ (U ∘ G) x := (show AnalyticAt ℂ U (G x) by rwa [hGz]).comp hG
  let W : ℂ → ℂ := fun w ↦ denom A (conj x) / denom A w
  have hW : AnalyticAt ℂ W x := analyticAt_const.fun_div
    ((analyticAt_const.fun_mul analyticAt_id).fun_add analyticAt_const) (denom_ne_zero A z)
  have hloc : (fun w : ℂ ↦ levelSixAnalyticJ (ofComplex w) -
      levelSixAnalyticJ (A • ofComplex w)) =ᶠ[𝓝 x] fun w ↦ F w - F (G w) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.coe_im_pos] with w hw
    let y : ℍ := ⟨w, hw⟩
    change _ = J w - levelSixAnalyticJ z - (J (G w) - levelSixAnalyticJ z)
    dsimp only [G]
    rw [show w = (y : ℂ) from rfl, realMobiusChart_coe hA]
    simp only [J, Function.comp_apply, ofComplex_apply]
    ring
  rw [analyticOrderAt_congr hloc]
  have hD : AnalyticAt ℂ (fun w ↦ F w - F (G w)) x := hF.fun_sub hGF
  apply hD.analyticOrderAt_eq_natCast.mpr
  refine ⟨fun w ↦ U w - W w ^ m * U (G w), hU.fun_sub ((hW.fun_pow m).fun_mul hAU), ?_, ?_⟩
  · change U x - fixedMobiusMultiplier A z ^ m * U (G x) ≠ 0
    rw [hGz]
    intro hz0
    have he' : (1 - fixedMobiusMultiplier A z ^ m) * U x = 0 := by
      linear_combination hz0
    exact (mul_ne_zero (sub_ne_zero.mpr hpow.symm) hU₀) he'
  · have hG' : Tendsto G (𝓝 x) (𝓝 x) := by
      simpa only [hGz] using hG.continuousAt.tendsto
    filter_upwards [he, (show F =ᶠ[𝓝 x] fun w ↦ (w - x) ^ m • U w from he).comp_tendsto hG',
      realMobiusChart_sub_fixed hA z hz] with w hw hw' hw''
    change F (G w) = (G w - x) ^ m • U (G w) at hw'
    change G w - x = (w - x) * W w at hw''
    rw [hw, hw', hw'', mul_pow]
    simp only [smul_eq_mul]
    ring

/-- At a point fixed by a real determinant-positive transformation, a
moving Hauptmodul factor has the full local order of the Hauptmodul. -/
theorem analyticOrderAt_fixed_moving_factor {A : GL (Fin 2) ℝ} (hA : 0 < A.det.val)
    (z : ℍ) (hz : A • z = z) (hmov : (fun w : ℍ ↦ levelSixAnalyticJ w -
      levelSixAnalyticJ (A • w)) ≠ 0) :
    analyticOrderAt (fun w : ℂ ↦ levelSixAnalyticJ (ofComplex w) -
      levelSixAnalyticJ (A • ofComplex w)) (z : ℂ) =
      analyticOrderAt (fun w : ℂ ↦ levelSixAnalyticJ (ofComplex w) - levelSixAnalyticJ z)
        (z : ℂ) := by
  obtain ⟨m, _, hm⟩ := exists_pos_order_levelSixAnalyticJ z
  rw [hm]
  apply analyticOrderAt_fixed_factor_of_pow_ne_one hA z hz hm
  intro he
  obtain ⟨g, B, hB, hg, hBz, hρ⟩ := exists_stabilizer_realMatrix_of_pow_eq_one z hm he
  apply hmov
  funext w
  have hh := fixedMobius_smul_eq_of_multiplier_eq hA hB z hz hBz hρ.symm w
  rw [hh, hg, levelSixAnalyticJ_invariant g.property, sub_self, Pi.zero_apply]


/-- A moving determinant factor vanishing anywhere in the upper half-plane
has exactly the local order of the Hauptmodul, including at ramified points. -/
theorem analyticOrderAt_levelSixMovingDeterminantCoset_of_zero {n : ℕ} (hn : 0 < n)
    (C : LevelSixMovingDeterminantCoset hn) (z : ℍ)
    (hz : levelSixDeterminantDiagonalFactor hn C.val z = 0) :
    analyticOrderAt (levelSixDeterminantDiagonalFactor hn C.val ∘ ofComplex) (z : ℂ) =
      analyticOrderAt (fun w : ℂ ↦ levelSixAnalyticJ (ofComplex w) - levelSixAnalyticJ z)
        (z : ℂ) := by
  let M := Quotient.out C.val
  have hz' : levelSixDeterminantDiagonalFactor hn (Quotient.mk _ M) z = 0 := by
    rw [Quotient.out_eq C.val]
    exact hz
  obtain ⟨w⟩ := (levelSixDeterminantDiagonalFactor_mk_eq_zero_iff hn M z).mp hz'
  obtain ⟨b, c, B, _, hB⟩ := levelSixDiagonalFixedWitness_exists_twist hn M z w
  let hp := Nat.mul_pos (levelSixAtkinDegree_pos b c) hn
  let A := B.realMatrix hp
  have hA : 0 < A.det.val := by
    dsimp only [A]
    rw [B.realMatrix_det]
    exact_mod_cast hp
  have hAz : A • z = z := (hB z).trans w.property
  have he (τ : ℍ) : levelSixDeterminantDiagonalFactor hn C.val τ =
      levelSixAnalyticJ τ - levelSixAnalyticJ (A • τ) := by
    dsimp only [A]
    rw [levelSixDeterminantDiagonalFactor_out, hB, levelSixAnalyticJ_invariant w.val.property]
  have hnz : (fun τ : ℍ ↦ levelSixAnalyticJ τ - levelSixAnalyticJ (A • τ)) ≠ 0 := by
    intro hh
    exact C.property ((funext he).trans hh)
  change analyticOrderAt (fun w : ℂ ↦ levelSixDeterminantDiagonalFactor hn C.val (ofComplex w))
    (z : ℂ) = _
  simp_rw [he]
  exact analyticOrderAt_fixed_moving_factor hA z hAz hnz

/-- The multiplicity in the actual diagonal polynomial is the number of
vanishing ordinary moving cosets at any point, even above a ramified value. -/
theorem rootMultiplicity_levelSixDeterminantDiagonalPolynomial {n : ℕ}
    (hn : 0 < n) (P : Polynomial ℂ)
    (hP : ∀ z : ℍ, P.eval (levelSixAnalyticJ z) = levelSixDeterminantDiagonalProduct hn z)
    (z : ℍ) : P.rootMultiplicity (levelSixAnalyticJ z) =
      Nat.card {C : LevelSixMovingDeterminantCoset hn //
        levelSixDeterminantDiagonalFactor hn C.val z = 0} := by
  classical
  let : Finite (LevelSixDeterminantCoset n) := finite_levelSixDeterminantCoset hn
  let : Fintype (LevelSixMovingDeterminantCoset hn) := Fintype.ofFinite _
  let f (C : LevelSixMovingDeterminantCoset hn) (w : ℂ) :=
    levelSixDeterminantDiagonalFactor hn C.val (ofComplex w)
  let p (C : LevelSixMovingDeterminantCoset hn) := levelSixDeterminantDiagonalFactor hn C.val z = 0
  obtain ⟨m, hm, ho⟩ := exists_pos_order_levelSixAnalyticJ z
  have hprod := analyticOrderAt_levelSixDeterminantDiagonalProduct_eq_rootMultiplicity_mul hn P hP z
  change analyticOrderAt (fun w ↦ ∏ C, f C w) (z : ℂ) = _ at hprod
  rw [ho, (analyticAt_finset_prod_and_order Finset.univ f (z : ℂ) (fun C _ ↦
    analyticAt_levelSixDeterminantDiagonalFactor hn C.val z)).2] at hprod
  have hpt (C : LevelSixMovingDeterminantCoset hn) :
      analyticOrderAt (f C) (z : ℂ) = if p C then (m : ℕ∞) else 0 := by
    by_cases h : p C
    · rw [ite_eq_left h, ← ho]
      exact analyticOrderAt_levelSixMovingDeterminantCoset_of_zero hn C z h
    · rw [ite_eq_right h, analyticOrderAt_eq_zero]
      refine Or.inr ?_
      simpa only [f, ofComplex_apply] using h
  simp only [hpt] at hprod
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    ← ENat.natCast_mul, ← ENat.natCast_mul, ENat.natCast_inj] at hprod
  apply Nat.eq_of_mul_eq_mul_right hm
  rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype (Finset.univ.filter p)
    (fun C ↦ by simp [p])]
  exact hprod.symm


/-- The ramification order of the genuine level-six Hauptmodul equals the
cardinality of the actual projective stabilizer. -/
theorem analyticOrderAt_levelSixAnalyticJ_eq_card_stabilizer (z : ℍ) :
    analyticOrderAt (fun w : ℂ ↦ levelSixAnalyticJ (ofComplex w) - levelSixAnalyticJ z) (z : ℂ) =
      (Nat.card (MulAction.stabilizer levelSixProjectiveGroup z) : ℕ∞) := by
  classical
  obtain ⟨m, hm, ho⟩ := exists_pos_order_levelSixAnalyticJ z
  rw [ho]
  apply ENat.natCast_inj.mpr
  let S := MulAction.stabilizer levelSixProjectiveGroup z
  let R := Polynomial.nthRootsFinset m (1 : ℂ)
  have hs : (S : Set levelSixProjectiveGroup).Finite :=
    ProperlyDiscontinuousSMul.finite_stabilizer z
  let : Finite S := hs.to_subtype
  choose A hA hAg using fun g : S ↦ levelSixProjectiveGroup_exists_realMatrix g.val
  have hAz (g : S) : A g • z = z := (hAg g z).trans g.property
  have hp (g : S) : fixedMobiusMultiplier (A g) z ^ m = 1 := by
    by_contra hpow
    have he := analyticOrderAt_fixed_factor_of_pow_ne_one (hA g) z (hAz g) ho hpow
    have htop : analyticOrderAt (fun w : ℂ ↦ levelSixAnalyticJ (ofComplex w) -
        levelSixAnalyticJ (A g • ofComplex w)) (z : ℂ) = ⊤ :=
      analyticOrderAt_eq_top.mpr (.of_forall (fun w ↦ by
        rw [hAg, levelSixAnalyticJ_invariant g.val.property, sub_self]))
    rw [htop] at he
    exact ENat.natCast_ne_top m he.symm
  let f (g : S) : R := ⟨fixedMobiusMultiplier (A g) z,
    (Polynomial.mem_nthRootsFinset hm 1).2 (hp g)⟩
  have hinj : Function.Injective f := by
    intro g h he
    have he' := congrArg Subtype.val he
    apply Subtype.ext
    apply Subtype.ext
    ext w
    rw [← hAg g, ← hAg h]
    exact congrArg ((↑) : ℍ → ℂ)
      (fixedMobius_smul_eq_of_multiplier_eq (hA g) (hA h) z (hAz g) (hAz h) he' w)
  have hsurj : Function.Surjective f := by
    intro r
    have hr : r.val ^ m = 1 := (Polynomial.mem_nthRootsFinset hm 1).mp r.property
    obtain ⟨g, B, hB, hBg, hBz, hρ⟩ := exists_stabilizer_realMatrix_of_pow_eq_one z ho hr
    let G : S := ⟨g, (hBg z).symm.trans hBz⟩
    use G
    apply Subtype.ext
    change fixedMobiusMultiplier (A G) z = r.val
    rw [← hρ, ← (hasDerivAt_realMobiusChart_fixed (A G) (hA G) z (hAz G)).deriv,
      ← (hasDerivAt_realMobiusChart_fixed B hB z hBz).deriv]
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.coe_im_pos] with w hw
    let τ : ℍ := ⟨w, hw⟩
    change realMobiusChart (A G) (τ : ℂ) = realMobiusChart B (τ : ℂ)
    rw [realMobiusChart_coe (hA G), realMobiusChart_coe hB, hAg G τ, hBg τ]
  have hR : Nat.card R = m := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    exact (Complex.isPrimitiveRoot_exp m hm.ne').card_nthRootsFinset
  exact hR.symm.trans (Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩)).symm


end NewmanParity
