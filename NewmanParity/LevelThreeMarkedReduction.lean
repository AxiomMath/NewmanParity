import NewmanParity.LevelThreeTateNormalization
import Definitions.Def_WeierstrassCurve_ReduceHom
import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Degree
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.ReduceModChar

/-!
# Reduction of the actual order-three marking

A geometric point of order three has integral affine coordinates at a place
above two. Its reduction is again a point of exact order three. The argument
uses the tangent relation to obtain the actual three-division equation.
-/

open IsLocalRing Polynomial WeierstrassCurve

namespace NewmanParity

private theorem orderThree_tangent {F : Type*} [Field F] [DecidableEq F]
    {W : WeierstrassCurve F} {x y : F} (h : W.toAffine.Nonsingular x y)
    (hP : addOrderOf (Affine.Point.some x y h) = 3) :
    let s := W.toAffine.slope x x y y
    y ≠ W.toAffine.negY x y ∧
      s * (2 * y + W.a₁ * x + W.a₃) = 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y ∧
      s ^ 2 + W.a₁ * s - 3 * x - W.a₂ = 0 := by
  let P : W.toAffine.Point := .some x y h
  have h₂P : P + P = -P := by
    rw [← add_eq_zero_iff_eq_neg, ← show (3 : ℕ) • P = (P + P) + P by abel]
    exact hP ▸ addOrderOf_nsmul_eq_zero P
  have hy : y ≠ W.toAffine.negY x y := by
    intro he
    exact Affine.Point.some_ne_zero h (neg_eq_zero.mp
      (h₂P.symm.trans (Affine.Point.add_self_of_Y_eq he)))
  let s := W.toAffine.slope x x y y
  have hden : y - W.toAffine.negY x y = 2 * y + W.a₁ * x + W.a₃ := by
    rw [Affine.negY]
    dsimp only [toAffine]
    ring
  have hs := Affine.slope_of_Y_ne rfl hy
  have hlin : s * (2 * y + W.a₁ * x + W.a₃) =
      3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y := by
    rw [← hden]
    apply (eq_div_iff (sub_ne_zero.mpr hy)).mp
    dsimp only [s]
    rw [hs]
  have hx : W.toAffine.addX x x s = x := by
    have hx' := Affine.Point.add_self_of_Y_ne (h₁ := h) hy
    have he := congrArg (fun Q : W.toAffine.Point ↦ Q.xRep 0) (hx'.symm.trans h₂P)
    simpa only [P, Affine.Point.xRep_some, Affine.Point.xRep_neg, Matrix.cons_val_zero] using he
  refine ⟨hy, hlin, ?_⟩
  dsimp only [Affine.addX, toAffine] at hx
  linear_combination hx

/-- The abscissa of every actual order-three point is a root of the usual
three-division polynomial, directly by the tangent formula. -/
theorem isRoot_Ψ₃_of_addOrderOf_eq_three {F : Type*} [Field F] [DecidableEq F]
    {W : WeierstrassCurve F} {x y : F} (h : W.toAffine.Nonsingular x y)
    (hP : addOrderOf (Affine.Point.some x y h) = 3) : W.Ψ₃.IsRoot x := by
  obtain ⟨_, hlin, hadd⟩ := orderThree_tangent h hP
  let s := W.toAffine.slope x x y y
  let d := 2 * y + W.a₁ * x + W.a₃
  let n := 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y
  change s * d = n at hlin
  change s ^ 2 + W.a₁ * s - 3 * x - W.a₂ = 0 at hadd
  have ht : n ^ 2 + W.a₁ * d * n - (3 * x + W.a₂) * d ^ 2 = 0 := by
    rw [← hlin]
    linear_combination d ^ 2 * hadd
  have he := (Affine.equation_iff x y).mp h.1
  dsimp only [toAffine] at he
  dsimp only [d, n] at ht
  rw [Polynomial.IsRoot, Ψ₃]
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_ofNat, eval_C, b₂, b₄, b₆, b₈]
  linear_combination -ht - (W.a₁ ^ 2 + 4 * W.a₂ + 12 * x) * he

variable {L : Type*} [Field L] [DecidableEq L] (A : ValuationSubring L)
variable [DecidableEq (ResidueField A)] [CharP (ResidueField A) 2]

omit [DecidableEq (ResidueField A)] in
/-- All affine abscissas of actual order-three points are integral at a place
of residue characteristic two. -/
theorem orderThree_abscissa_mem_valuationSubring (W : WeierstrassCurve A) {x y : L}
    (h : (W.map A.subtype).toAffine.Nonsingular x y)
    (hP : addOrderOf (Affine.Point.some x y h) = 3) : x ∈ A := by
  have h3 : (3 : ResidueField A) = 1 := by reduce_mod_char!
  have hunit : IsUnit (3 : A) := (residue_ne_zero_iff_isUnit _).mp (by
    rw [map_ofNat, h3]
    exact one_ne_zero)
  obtain ⟨u, hu⟩ := hunit
  let f := C ((u⁻¹ : Aˣ) : A) * W.Ψ₃
  have hf : f.Monic := by
    change (C ((u⁻¹ : Aˣ) : A) * W.Ψ₃).leadingCoeff = 1
    rw [leadingCoeff_mul, leadingCoeff_C, W.leadingCoeff_Ψ₃ (hu ▸ u.ne_zero), ← hu]
    exact u.inv_mul
  have hroot := isRoot_Ψ₃_of_addOrderOf_eq_three h hP
  change _ = 0 at hroot
  rw [map_Ψ₃, eval_map] at hroot
  have hI : IsIntegral A x := ⟨f, hf, by
    dsimp only [f]
    change eval₂ A.subtype x (C ((u⁻¹ : Aˣ) : A) * W.Ψ₃) = 0
    rw [eval₂_mul, hroot, mul_zero]⟩
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp hI
  change (r : L) = x at hr
  exact hr ▸ r.property

/-- A good-reduction map at two carries an actual affine point of order three to
an affine point of the same exact order. -/
theorem addOrderOf_reduceHom_eq_three (W : WeierstrassCurve A)
    (hΔ : (W.map (residue A)).Δ ≠ 0) {x y : L}
    (h : (W.map A.subtype).toAffine.Nonsingular x y)
    (hP : addOrderOf (Affine.Point.some x y h) = 3) :
    addOrderOf (reduceHom hΔ (Affine.Point.some x y h)) = 3 := by
  have hx := orderThree_abscissa_mem_valuationSubring A W h hP
  have hne : reduceHom hΔ (Affine.Point.some x y h) ≠ 0 := by
    change reducePoint hΔ (Affine.Point.some x y h) ≠ 0
    rw [reducePoint_some_of_mem hΔ h hx]
    exact Affine.Point.some_ne_zero _
  have hdvd : addOrderOf (reduceHom hΔ (Affine.Point.some x y h)) ∣ 3 := by
    apply addOrderOf_dvd_of_nsmul_eq_zero
    rw [← map_nsmul, ← hP, addOrderOf_nsmul_eq_zero, map_zero]
  exact ((Nat.dvd_prime Nat.prime_three).mp hdvd).resolve_left
    (fun he ↦ hne (AddMonoid.addOrderOf_eq_one_iff.mp he))

/-- The normalized Tate source equation over the valuation ring. -/
def levelThreeIntegralTateSource {R : Type*} [CommRing R] (b : R) : WeierstrassCurve R :=
  ⟨1, 0, b, 0, 0⟩

/-- The integral normalized Vélu equation for the mark `(0,0)` on the Tate source.
This definition specifies the coefficients, not a generic-fibre quotient theorem. -/
def levelThreeIntegralTateTarget {R : Type*} [CommRing R] (b : R) : WeierstrassCurve R :=
  ⟨1, 0, b, -5 * b, -b - 7 * b ^ 2⟩

omit [DecidableEq L] [DecidableEq (ResidueField A)] [CharP (ResidueField A) 2] in
/-- The normalized integral source equation reduces coefficientwise to the Tate source. -/
theorem map_levelThreeIntegralTateSource (b : A) :
    (levelThreeIntegralTateSource b).map (residue A) = levelThreeTateCurve (residue A b) := by
  simp [levelThreeIntegralTateSource, levelThreeTateCurve_def, WeierstrassCurve.map]

omit [DecidableEq L] [DecidableEq (ResidueField A)] in
/-- The integral normalized Vélu coefficients give the explicit characteristic-two
Tate quotient equation after reduction. -/
theorem map_levelThreeIntegralTateTarget (b : A) :
    (levelThreeIntegralTateTarget b).map (residue A) = levelThreeTateTarget (residue A b) := by
  rw [levelThreeTateTarget_def, levelThreeIntegralTateTarget]
  ext
  · simp
  · simp
  · simp
  · simp only [map_a₄, map_mul, map_neg, map_ofNat]
    ring_nf
    reduce_mod_char!
  · simp only [map_a₆, map_sub, map_neg, map_mul, map_pow, map_ofNat]
    ring_nf
    reduce_mod_char!

omit [DecidableEq (ResidueField A)] in
/-- The same ordinary order-three mark admits a Tate normalization defined over
the valuation ring. The integral change of variables and its reduction send
that mark to the affine origin; the normalized residue parameter is smooth. -/
theorem exists_integral_levelThreeTateNormalization (W : WeierstrassCurve A)
    (hΔ : (W.map (residue A)).Δ ≠ 0) (ha₁ : (residue A) W.a₁ ≠ 0)
    {x y : L} (h : (W.map A.subtype).toAffine.Nonsingular x y)
    (hP : addOrderOf (Affine.Point.some x y h) = 3) :
    ∃ (b : A) (C : VariableChange A),
      A.subtype C.r = x ∧ A.subtype C.t = y ∧ C • W = levelThreeIntegralTateSource b ∧
      (C.map (residue A)) • (W.map (residue A)) = levelThreeTateCurve (residue A b) ∧
      residue A b ≠ 0 ∧ residue A b + 1 ≠ 0 := by
  classical
  have hx := orderThree_abscissa_mem_valuationSubring A W h hP
  have hy := Affine.Y_mem_of_X_mem W h.1 hx
  let r : A := ⟨x, hx⟩
  let z : A := ⟨y, hy⟩
  let W₀ := W.map (residue A)
  let d : A := 2 * z + W.a₁ * r + W.a₃
  let n : A := 3 * r ^ 2 + 2 * W.a₂ * r + W.a₄ - W.a₁ * z
  have hRed : W₀.toAffine.Nonsingular (residue A r) (residue A z) :=
    Affine.nonsingular_residue W hΔ h.1
  have hRedOrder : addOrderOf (Affine.Point.some _ _ hRed) = 3 := by
    have hq := addOrderOf_reduceHom_eq_three A W hΔ h hP
    change addOrderOf (reducePoint hΔ (Affine.Point.some x y h)) = 3 at hq
    rw [reducePoint_some_of_mem hΔ h hx] at hq
    exact hq
  have hRedNeg := (orderThree_tangent hRed hRedOrder).1
  have hd : residue A d ≠ 0 := by
    rw [← sub_ne_zero] at hRedNeg
    apply hRedNeg.imp
    intro he
    rw [Affine.negY]
    dsimp only [W₀, toAffine]
    dsimp only [d] at he
    simp only [map_add, map_mul, map_ofNat] at he
    rw [map_a₁, map_a₃]
    linear_combination he
  obtain ⟨δ, hδ⟩ := (residue_ne_zero_iff_isUnit d).mp hd
  let s : A := n * (↑δ⁻¹ : A)
  have hsd : s * d = n := by
    change n * (↑δ⁻¹ : A) * d = n
    rw [← hδ, mul_assoc, δ.inv_mul, mul_one]
  let V := W.map A.subtype
  let m := V.toAffine.slope x x y y
  obtain ⟨_, hlin, hadd⟩ := orderThree_tangent h hP
  have hsd_L : A.subtype s = m := by
    have hd' : A.subtype d ≠ 0 := fun he ↦
      ((residue_ne_zero_iff_isUnit d).mp hd).ne_zero
        (A.subtype_injective (he.trans (map_zero _).symm))
    apply mul_right_cancel₀ hd'
    rw [← map_mul, hsd]
    dsimp only [n, d, m, V]
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
    exact hlin.symm
  have haddA : s ^ 2 + W.a₁ * s - 3 * r - W.a₂ = 0 := by
    apply A.subtype_injective
    simp only [map_sub, map_add, map_pow, map_mul, map_ofNat, map_zero, hsd_L]
    exact hadd
  have heqA : z ^ 2 + W.a₁ * r * z + W.a₃ * z -
      (r ^ 3 + W.a₂ * r ^ 2 + W.a₄ * r + W.a₆) = 0 := by
    apply A.subtype_injective
    simp only [map_sub, map_add, map_pow, map_mul, map_zero]
    exact sub_eq_zero.mpr ((Affine.equation_iff x y).mp h.1)
  let a := W.a₁ + 2 * s
  have ha : residue A a ≠ 0 := by
    simp only [a, map_add, map_mul, map_ofNat, show (2 : ResidueField A) = 0 from
      CharP.cast_eq_zero _ 2, zero_mul, add_zero]
    exact ha₁
  obtain ⟨u, hu⟩ := (residue_ne_zero_iff_isUnit a).mp ha
  let b : A := (↑u⁻¹ : A) ^ 3 * d
  let C : VariableChange A := ⟨u, r, s, z⟩
  have he : C • W = levelThreeIntegralTateSource b := by
    rw [levelThreeIntegralTateSource]
    apply WeierstrassCurve.ext
    · rw [variableChange_a₁]
      change (↑u⁻¹ : A) * a = 1
      rw [← hu, u.inv_mul]
    · rw [variableChange_a₂]
      change _ * (W.a₂ - s * W.a₁ + 3 * r - s ^ 2) = 0
      have hz : W.a₂ - s * W.a₁ + 3 * r - s ^ 2 = 0 := by linear_combination -haddA
      rw [hz, mul_zero]
    · rw [variableChange_a₃]
      change (↑u⁻¹ : A) ^ 3 * (W.a₃ + r * W.a₁ + 2 * z) = b
      dsimp only [b, d]
      ring
    · rw [variableChange_a₄]
      change _ * (W.a₄ - s * W.a₃ + 2 * r * W.a₂ -
        (z + r * s) * W.a₁ + 3 * r ^ 2 - 2 * s * z) = 0
      have hz : W.a₄ - s * W.a₃ + 2 * r * W.a₂ -
          (z + r * s) * W.a₁ + 3 * r ^ 2 - 2 * s * z = 0 := by
        dsimp only [d, n] at hsd
        linear_combination -hsd
      rw [hz, mul_zero]
    · rw [variableChange_a₆]
      change _ * (W.a₆ + r * W.a₄ + r ^ 2 * W.a₂ + r ^ 3 -
        z * W.a₃ - z ^ 2 - r * z * W.a₁) = 0
      have hz : W.a₆ + r * W.a₄ + r ^ 2 * W.a₂ + r ^ 3 -
          z * W.a₃ - z ^ 2 - r * z * W.a₁ = 0 := by linear_combination -heqA
      rw [hz, mul_zero]
  have he₀ : (C.map (residue A)) • W₀ = levelThreeTateCurve (residue A b) := by
    dsimp only [W₀]
    rw [map_variableChange, he, map_levelThreeIntegralTateSource A b]
  let : W₀.IsElliptic := ⟨isUnit_iff_ne_zero.mpr hΔ⟩
  have hΔb : (residue A b) ^ 3 * (residue A b + 1) ≠ 0 := by
    rw [← levelThreeTateCurve_delta, ← he₀]
    exact isUnit_iff_ne_zero.mp ((C.map (residue A)) • W₀).isUnit_Δ
  exact ⟨b, C, rfl, rfl, he, he₀, fun hc ↦ hΔb (by simp [hc]),
    (mul_ne_zero_iff.mp hΔb).2⟩

end NewmanParity
