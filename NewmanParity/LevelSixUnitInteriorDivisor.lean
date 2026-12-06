module

public import NewmanParity.LevelSixUnitFixedPoints
import all NewmanParity.LevelSixUnitFixedPoints
import all NewmanParity.LevelSixDiagonalOrder
import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Interior divisor of the ordinary trace-unit determinant product

The polynomial formed from the actual ordinary fixed orbits cancels exactly
all interior zeros. The cancellation is holomorphic and nowhere zero,
including at every CM point of the determinant product.
-/

public section

open Complex Filter Polynomial UpperHalfPlane Topology
open scoped BigOperators

namespace NewmanParity

/-- The monic polynomial of the actual interior divisor, with each signed
trace and each ordinary oriented form orbit counted once. -/
@[expose] noncomputable def levelSixUnitInteriorPolynomial (n : ℕ) : Polynomial ℂ :=
  letI := finite_levelSixUnitFixedOrbit n
  letI : Fintype (LevelSixUnitFixedOrbit n) := Fintype.ofFinite _
  ∏ q : LevelSixUnitFixedOrbit n, (X - C (levelSixUnitFixedOrbitValue q))

/-- The fixed-orbit polynomial is monic. -/
theorem monic_levelSixUnitInteriorPolynomial (n : ℕ) :
    (levelSixUnitInteriorPolynomial n).Monic := by
  classical
  letI := finite_levelSixUnitFixedOrbit n
  letI : Fintype (LevelSixUnitFixedOrbit n) := Fintype.ofFinite _
  exact monic_prod_of_monic _ _ (fun _ _ ↦ monic_X_sub_C _)

/-- The total interior degree counts all signed oriented fixed orbits. -/
theorem natDegree_levelSixUnitInteriorPolynomial (n : ℕ) :
    (levelSixUnitInteriorPolynomial n).natDegree = Nat.card (LevelSixUnitFixedOrbit n) := by
  classical
  let := finite_levelSixUnitFixedOrbit n
  let : Fintype (LevelSixUnitFixedOrbit n) := Fintype.ofFinite _
  unfold levelSixUnitInteriorPolynomial
  rw [natDegree_finsetProd_X_sub_C_eq_card, Finset.card_univ, Nat.card_eq_fintype_card]

/-- The next coefficient is the negative sum over the actual interior divisor. -/
theorem nextCoeff_levelSixUnitInteriorPolynomial (n : ℕ) :
    letI := finite_levelSixUnitFixedOrbit n
    letI : Fintype (LevelSixUnitFixedOrbit n) := Fintype.ofFinite _
    (levelSixUnitInteriorPolynomial n).nextCoeff =
      -∑ q : LevelSixUnitFixedOrbit n, levelSixUnitFixedOrbitValue q :=
  prod_X_sub_C_nextCoeff _

/-- The analytic order of the interior polynomial at the ordinary coordinate
counts precisely the actual signed ordinary fixed orbits above that point. -/
theorem analyticOrderAt_levelSixUnitInteriorPolynomial (n : ℕ) (z : ℍ) :
    analyticOrderAt ((levelSixUnitInteriorPolynomial n).eval ∘
      (levelSixOrdinaryX ∘ ofComplex)) (z : ℂ) =
      (Nat.card {q : LevelSixUnitFixedOrbit n //
        levelSixUnitFixedOrbitValue q = levelSixOrdinaryX z} : ℕ∞) := by
  classical
  letI := finite_levelSixUnitFixedOrbit n
  letI : Fintype (LevelSixUnitFixedOrbit n) := Fintype.ofFinite _
  let X := levelSixOrdinaryX ∘ ofComplex
  let f (q : LevelSixUnitFixedOrbit n) := fun w : ℂ ↦ X w - levelSixUnitFixedOrbitValue q
  let p (q : LevelSixUnitFixedOrbit n) := levelSixUnitFixedOrbitValue q = levelSixOrdinaryX z
  have hF : (levelSixUnitInteriorPolynomial n).eval ∘ X = fun w ↦ ∏ q, f q w := by
    funext w
    simp only [levelSixUnitInteriorPolynomial, Function.comp_apply, Polynomial.eval_prod, f,
      eval_sub, eval_X, eval_C]
  have hX : AnalyticAt ℂ X (z : ℂ) := analyticAt_levelSixOrdinaryX z
  rw [show levelSixOrdinaryX ∘ ofComplex = X from rfl, hF,
    (analyticAt_finset_prod_and_order Finset.univ f (z : ℂ) (fun _ _ ↦
      hX.fun_sub analyticAt_const)).2]
  have hpt (q : LevelSixUnitFixedOrbit n) :
      analyticOrderAt (f q) (z : ℂ) = if p q then 1 else 0 := by
    by_cases hq : p q
    · rw [ite_eq_left hq]
      apply (hX.fun_sub (analyticAt_const (v := levelSixUnitFixedOrbitValue q)))
        |>.analyticOrderAt_eq_one_of_zero_deriv_ne_zero
      · change X (z : ℂ) - levelSixUnitFixedOrbitValue q = 0
        exact sub_eq_zero.mpr ((congrArg levelSixOrdinaryX (ofComplex_apply z)).trans hq.symm)
      · change deriv (fun w : ℂ ↦ X w - levelSixUnitFixedOrbitValue q) (z : ℂ) ≠ 0
        rw [(hX.differentiableAt.hasDerivAt.sub_const (levelSixUnitFixedOrbitValue q)).deriv]
        exact deriv_levelSixOrdinaryX_ne_zero z
    · rw [ite_eq_right hq, analyticOrderAt_eq_zero]
      exact Or.inr (by simpa only [f, X, p, Function.comp_apply, ofComplex_apply, sub_ne_zero,
        ne_comm] using hq)
  simp only [hpt, Finset.sum_boole]
  congr 1
  rw [Nat.card_eq_fintype_card]
  exact (Fintype.card_of_subtype _ (fun q ↦ by simp [p])).symm

private theorem local_analytic_quotient {x : ℂ} {F G : ℂ → ℂ} {m : ℕ}
    (hF : AnalyticAt ℂ F x) (hG : AnalyticAt ℂ G x)
    (hmF : analyticOrderAt F x = m) (hmG : analyticOrderAt G x = m) :
    ∃ U, AnalyticAt ℂ U x ∧ U x ≠ 0 ∧
      (F =ᶠ[𝓝 x] fun w ↦ G w * U w) ∧
      ∀ᶠ w in 𝓝 x, w ≠ x → G w ≠ 0 := by
  obtain ⟨A, hA, hA₀, heA⟩ := hF.analyticOrderAt_eq_natCast.mp hmF
  obtain ⟨B, hB, hB₀, heB⟩ := hG.analyticOrderAt_eq_natCast.mp hmG
  have hB' : ∀ᶠ w in 𝓝 x, B w ≠ 0 :=
    hB.continuousAt.eventually_ne hB₀
  refine ⟨fun w ↦ A w / B w, hA.fun_div hB hB₀, div_ne_zero hA₀ hB₀, ?_, ?_⟩
  · filter_upwards [heA, heB, hB'] with w hAw hBw hne
    rw [hAw, hBw, smul_eq_mul, smul_eq_mul, mul_assoc, mul_div_cancel₀ _ hne]
  · filter_upwards [heB, hB'] with w hBw hne hw
    rw [hBw, smul_eq_mul]
    exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hw)) hne

/-- The ordinary trace-unit product divided by the monic polynomial of its
actual interior zeros extends across all of those zeros as a nowhere-zero
holomorphic function. -/
theorem exists_levelSixUnitInteriorQuotient {n : ℕ} (hn : 0 < n) (h6 : 6 ∣ n) :
    ∃ U : ℍ → ℂ,
      (∀ z : ℍ, AnalyticAt ℂ (U ∘ ofComplex) (z : ℂ)) ∧ (∀ z, U z ≠ 0) ∧
      ∀ z, levelSixUnitDeterminantProduct hn z =
        (levelSixUnitInteriorPolynomial n).eval (levelSixOrdinaryX z) * U z := by
  classical
  let F := levelSixUnitDeterminantProduct hn ∘ ofComplex
  let G := (levelSixUnitInteriorPolynomial n).eval ∘ (levelSixOrdinaryX ∘ ofComplex)
  have hl (z : ℍ) : ∃ V, AnalyticAt ℂ V (z : ℂ) ∧ V (z : ℂ) ≠ 0 ∧
      (F =ᶠ[𝓝 (z : ℂ)] fun w ↦ G w * V w) ∧
      ∀ᶠ w in 𝓝 (z : ℂ), w ≠ (z : ℂ) → G w ≠ 0 := by
    apply local_analytic_quotient (m := Nat.card {q : LevelSixUnitFixedOrbit n //
      levelSixUnitFixedOrbitValue q = levelSixOrdinaryX z})
    · let := finite_levelSixUnitDeterminantCoset hn
      let : Fintype (LevelSixUnitDeterminantCoset n) := Fintype.ofFinite _
      exact (analyticAt_finset_prod_and_order Finset.univ
        (fun C ↦ levelSixUnitDeterminantFactor hn C ∘ ofComplex) (z : ℂ)
        (fun C _ ↦ analyticAt_levelSixUnitDeterminantFactor hn C z)).1
    · have hX := analyticAt_levelSixOrdinaryX z
      have hG' : AnalyticAt ℂ (levelSixUnitInteriorPolynomial n).eval
          ((levelSixOrdinaryX ∘ ofComplex) (z : ℂ)) :=
        AnalyticOnNhd.eval_polynomial _ _ trivial
      exact hG'.comp hX
    · rw [show F = levelSixUnitDeterminantProduct hn ∘ ofComplex from rfl,
        analyticOrderAt_levelSixUnitDeterminantProduct,
        Nat.card_congr (levelSixUnitVanishingCosetEquivOrbitFiber hn h6 z)]
    · exact analyticOrderAt_levelSixUnitInteriorPolynomial n z
  choose V hV hv hFV hG using hl
  let U (z : ℍ) := V z (z : ℂ)
  have hFac (z : ℍ) : F (z : ℂ) = G (z : ℂ) * U z := (hFV z).eq_of_nhds
  refine ⟨U, ?_, hv, ?_⟩
  · intro z
    apply (hV z).congr
    filter_upwards [hFV z, hG z, isOpen_upperHalfPlaneSet.mem_nhds z.coe_im_pos] with w hfw hgw hw
    let u : ℍ := ⟨w, hw⟩
    change V z (u : ℂ) = U (ofComplex (u : ℂ))
    rw [ofComplex_apply]
    by_cases he : (u : ℂ) = (z : ℂ)
    · obtain rfl : u = z := UpperHalfPlane.ext he
      rfl
    · exact mul_left_cancel₀ (hgw he) (hfw.symm.trans (hFac u))
  · intro z
    simpa only [F, G, Function.comp_apply, ofComplex_apply] using hFac z

end NewmanParity
