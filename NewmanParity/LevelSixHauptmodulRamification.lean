module

public import NewmanParity.AnalyticPowerCoordinate
public import NewmanParity.LevelSixHauptmodulFibers
public import NewmanParity.LevelSixStabilizers
public import NewmanParity.LevelSixDiagonalFactors
import all NewmanParity.LevelSixOrbitMap
import all NewmanParity.LevelSixDiagonalFactors

/-!
# Simple zeros at split level-six CM points

A point with trivial projective stabilizer has a neighborhood with no
nonidentity overlapping translates. Since the actual Hauptmodul separates
orbits, it is locally injective on this neighborhood and has nonzero
complex derivative. Thus individual elliptic diagonal factors at split
CM points have exactly simple zeros.
-/

public section

open Complex Filter UpperHalfPlane Set Topology
open scoped MatrixGroups

namespace NewmanParity

/-- The eta Hauptmodul is unramified at any point with trivial actual
projective stabilizer. -/
theorem deriv_levelSixAnalyticJ_ne_zero_of_trivial_stabilizer (z : ℍ)
    (hst : ∀ g : levelSixProjectiveGroup, g.val z = z → g = 1) :
    deriv (levelSixAnalyticJ ∘ ofComplex) (z : ℂ) ≠ 0 := by
  obtain ⟨U, hU, hsep⟩ :=
    ProperlyDiscontinuousSMul.exists_nhds_image_smul_eq_self levelSixProjectiveGroup z
  let V := ((↑) : ℍ → ℂ) '' U
  have hV : V ∈ 𝓝 (z : ℂ) := isOpenEmbedding_coe.isOpenMap.image_mem_nhds hU
  apply deriv_ne_zero_of_locally_injOn
    (analyticOnNhd_levelSixAnalyticJ (z : ℂ) z.coe_im_pos) hV
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ he
  simp only [Function.comp_apply, ofComplex_apply] at he
  obtain ⟨g, hg⟩ := (levelSixAnalyticJ_eq_iff_projective x y).mp he
  have hfix := hsep g ⟨y, ⟨x, hx, hg⟩, hy⟩
  change g.val z = z at hfix
  obtain rfl := hst g hfix
  change x = y at hg
  rw [hg]

/-- The actual level-six eta Hauptmodul is unramified at each split CM point,
including points of imprimitive forms. -/
theorem deriv_levelSixAnalyticJ_ne_zero_split_CM {d : ℕ} (hd : 0 < d)
    (hD : d ≡ 23 [MOD 24]) (Q : LevelSixCMForm d) :
    deriv (levelSixAnalyticJ ∘ ofComplex) (Q.point hd : ℂ) ≠ 0 := by
  apply deriv_levelSixAnalyticJ_ne_zero_of_trivial_stabilizer
  intro g hg
  let S := levelSixCMStabilizer hd Q
  have hgS : g ∈ S := (mem_levelSixCMStabilizer_iff hd Q g).mpr hg
  let hS : Subsingleton S :=
    (Nat.card_eq_one_iff_unique.mp (card_levelSixCMStabilizer_split hd hD Q)).1
  exact congrArg Subtype.val (Subsingleton.elim (⟨g, hgS⟩ : S) (1 : S))

private theorem analyticAt_split_diagonalFactor {n : ℕ} {r : ℤ} {β : ZMod 12}
    (M : LevelSixEllipticMatrix n r β) (hn : 0 < n) (z : ℍ)
    (hfix : M.realMatrix hn • z = z) :
    AnalyticAt ℂ (fun w : ℂ ↦ levelSixAnalyticJ (ofComplex w) -
      levelSixAnalyticJ (M.realMatrix hn • ofComplex w)) (z : ℂ) := by
  let J := levelSixAnalyticJ ∘ ofComplex
  have hJ : AnalyticAt ℂ J (z : ℂ) := analyticOnNhd_levelSixAnalyticJ (z : ℂ) z.coe_im_pos
  have hMz : M.complexMobius (z : ℂ) = (z : ℂ) := by rw [M.complexMobius_eq_smul hn, hfix]
  have hJ' : AnalyticAt ℂ J (M.complexMobius (z : ℂ)) := hMz.symm ▸ hJ
  have hdenom : (M.matrix 1 0 : ℂ) * (z : ℂ) + (M.matrix 1 1 : ℂ) ≠ 0 := by
    intro h
    have hi := congrArg Complex.im h
    rw [zero_im] at hi
    exact (matrix_denom_im M z).ne' hi
  have hM : AnalyticAt ℂ M.complexMobius (z : ℂ) := by
    exact ((analyticAt_const.mul analyticAt_id).add analyticAt_const).div
      ((analyticAt_const.mul analyticAt_id).add analyticAt_const) hdenom
  have h := hJ.sub (hJ'.comp hM)
  apply h.congr
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.coe_im_pos] with w hw
  let τ : ℍ := ⟨w, hw⟩
  change J w - J (M.complexMobius w) = _
  rw [show w = (τ : ℂ) from rfl, M.complexMobius_eq_smul hn]
  simp only [J, Function.comp_apply, ofComplex_apply]

/-- An actual elliptic diagonal factor has analytic order one at its fixed
point when the discriminant is in the split progression. -/
theorem analyticOrderAt_levelSixDiagonalFactor_split {n d : ℕ} {r : ℤ} {β : ZMod 12}
    (hd : 0 < d) (hD : (d : ℤ) = 4 * n - r ^ 2) (hds : d ≡ 23 [MOD 24])
    (hn : 0 < n) (M : LevelSixEllipticMatrix n r β) (z : ℍ)
    (hfix : M.realMatrix hn • z = z) :
    analyticOrderAt (fun w : ℂ ↦ levelSixAnalyticJ (ofComplex w) -
      levelSixAnalyticJ (M.realMatrix hn • ofComplex w)) (z : ℂ) = 1 := by
  apply (analyticAt_split_diagonalFactor M hn z hfix).analyticOrderAt_eq_one_of_zero_deriv_ne_zero
  · simp only [ofComplex_apply, hfix, sub_self]
  · apply (deriv_levelSixDiagonalFactor_ne_zero_iff hn M z hfix).mpr
    rw [(M.realMatrix_smul_eq_self_iff hd hD hn z).mp hfix]
    exact deriv_levelSixAnalyticJ_ne_zero_split_CM hd hds (M.toOrientedForm hD).val

end NewmanParity
