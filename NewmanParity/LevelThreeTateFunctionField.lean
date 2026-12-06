module

public import NewmanParity.LevelThreeTateQuotient
import Mathlib.Algebra.CharP.Algebra
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.Adjoin.Polynomial.Transcendental
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.ReduceModChar

/-!
# The pullback of function fields for the characteristic-two Tate isogeny

The same rational coordinate functions used on geometric points give an
embedding of the target function field into the source function field.
-/

public section

open Polynomial WeierstrassCurve
open scoped Polynomial.Bivariate

namespace NewmanParity

variable {F : Type*} [Field F]

/-- The affine `x` coordinate in a Weierstrass function field. -/
noncomputable def affineFunctionFieldX (W : WeierstrassCurve F) : W.toAffine.FunctionField :=
  algebraMap F[X] W.toAffine.FunctionField X

/-- The affine `y` coordinate in a Weierstrass function field. -/
noncomputable def affineFunctionFieldY (W : WeierstrassCurve F) : W.toAffine.FunctionField :=
  algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
    (AdjoinRoot.root W.toAffine.polynomial)

private theorem affineFunctionFieldX_transcendental (W : WeierstrassCurve F) :
    Transcendental F (affineFunctionFieldX W) := by
  let A := W.toAffine.CoordinateRing
  let L := W.toAffine.FunctionField
  have hinj : Function.Injective (algebraMap F[X] L) := by
    rw [IsScalarTower.algebraMap_eq F[X] A L]
    exact (IsFractionRing.injective A L).comp (FaithfulSMul.algebraMap_injective F[X] A)
  exact (isAlgebraic_algHom_iff (IsScalarTower.toAlgHom F F[X] L) hinj).not.mpr
    (transcendental_X F)

private theorem eval₂_affine_polynomial {L : Type*} [Field L] [Algebra F L]
    (W : WeierstrassCurve F) (x y : L) :
    W.toAffine.polynomial.eval₂ (aeval x).toRingHom y =
      y ^ 2 + (algebraMap F L W.a₁ * x + algebraMap F L W.a₃) * y -
        (x ^ 3 + algebraMap F L W.a₂ * x ^ 2 + algebraMap F L W.a₄ * x + algebraMap F L W.a₆) := by
  simp [Affine.polynomial, eval₂_pow]

private theorem affineFunctionField_aeval (W : WeierstrassCurve F) :
    (aeval (R := F) (affineFunctionFieldX W)).toRingHom =
      algebraMap F[X] W.toAffine.FunctionField := by
  ext <;> simp [affineFunctionFieldX,
    IsScalarTower.algebraMap_apply F F[X] W.toAffine.FunctionField]

private theorem affineFunctionField_equation (W : WeierstrassCurve F) :
    W.toAffine.polynomial.eval₂ (aeval (affineFunctionFieldX W)).toRingHom
      (affineFunctionFieldY W) = 0 := by
  rw [affineFunctionField_aeval,
    IsScalarTower.algebraMap_eq F[X] W.toAffine.CoordinateRing W.toAffine.FunctionField]
  rw [affineFunctionFieldY, ← hom_eval₂]
  rw [show algebraMap F[X] W.toAffine.CoordinateRing = AdjoinRoot.of W.toAffine.polynomial
    from rfl, AdjoinRoot.eval₂_root, map_zero]

variable [CharP F 2]

local notation "Src[" b "]" =>
  Affine.FunctionField (WeierstrassCurve.toAffine (levelThreeTateCurve b))
local notation "Tgt[" b "]" =>
  Affine.FunctionField (WeierstrassCurve.toAffine (levelThreeTateTarget b))
local notation "x₀[" b "]" => affineFunctionFieldX (levelThreeTateCurve b)
local notation "y₀[" b "]" => affineFunctionFieldY (levelThreeTateCurve b)
local notation "b₀[" b "]" => algebraMap F (Src[b]) b
local notation "x₁[" b "]" => levelThreeTateQuotientX (b₀[b]) (x₀[b])
local notation "y₁[" b "]" => levelThreeTateQuotientY (b₀[b]) (x₀[b]) (y₀[b])

omit [CharP F 2] in
private theorem tateX_ne_zero (b : F) : x₀[b] ≠ 0 := by
  intro h
  apply affineFunctionFieldX_transcendental (levelThreeTateCurve b)
  rw [h]
  exact isAlgebraic_zero

private noncomputable def tateXEquation {L : Type*} [CommRing L] (b u : L) : L[X] :=
  X ^ 3 + C u * X ^ 2 + C b * X + C (b ^ 2)

private theorem tateXEquation_monic {L : Type*} [CommRing L] [Nontrivial L] (b u : L) :
    (tateXEquation b u).Monic := by
  have hdeg : (C u * X ^ 2 + C b * X + C (b ^ 2) : L[X]).degree < (↑(3 : ℕ) : WithBot ℕ) := by
    compute_degree!
  rw [tateXEquation, add_assoc (X ^ 3), add_assoc (X ^ 3)]
  exact (monic_X_pow 3).add_of_left (
    by simpa only [degree_X_pow] using hdeg)

private theorem tateXEquation_aeval (b : F) {I : IntermediateField F (Src[b])}
    (h : x₁[b] ∈ I) :
    aeval (x₀[b]) (tateXEquation ⟨b₀[b], I.algebraMap_mem b⟩ (⟨x₁[b], h⟩ : I)) = 0 := by
  let : CharP (Src[b]) 2 := charP_of_injective_algebraMap (algebraMap F (Src[b])).injective 2
  have hx := tateX_ne_zero b
  simp only [tateXEquation, map_add, map_mul, map_pow, aeval_X, aeval_C,
    IntermediateField.algebraMap_apply]
  change (x₀[b]) ^ 3 + (x₁[b]) * (x₀[b]) ^ 2 + (b₀[b]) * (x₀[b]) + (b₀[b]) ^ 2 = 0
  rw [levelThreeTateQuotientX_def]
  field_simp
  ring_nf
  reduce_mod_char!

private theorem tateTargetX_transcendental (b : F) : Transcendental F (x₁[b]) := by
  intro h
  let I := IntermediateField.adjoin F {x₁[b]}
  let : Algebra.IsAlgebraic F I := IntermediateField.isAlgebraic_adjoin_simple h.isIntegral
  let : Algebra.IsIntegral F I := ⟨fun z ↦ (Algebra.IsAlgebraic.isAlgebraic z).isIntegral⟩
  have hx : x₁[b] ∈ I := IntermediateField.mem_adjoin_simple_self F _
  have hInt : IsIntegral I (x₀[b]) :=
    ⟨_, tateXEquation_monic _ _, tateXEquation_aeval b hx⟩
  exact affineFunctionFieldX_transcendental (levelThreeTateCurve b)
    (isIntegral_trans (R := F) (A := I) _ hInt).isAlgebraic

private theorem eval₂_tateTarget_at_quotient (b : F) :
    (levelThreeTateTarget b).toAffine.polynomial.eval₂ (aeval (x₁[b])).toRingHom (y₁[b]) = 0 := by
  let : CharP (Src[b]) 2 := charP_of_injective_algebraMap (algebraMap F (Src[b])).injective 2
  have neg_id (z : Src[b]) : -z = z := by
    have h₂ : (2 : Src[b]) = 0 := CharP.cast_eq_zero _ 2
    linear_combination -z * h₂
  have h := affineFunctionField_equation (levelThreeTateCurve b)
  rw [eval₂_affine_polynomial] at h ⊢
  simp only [levelThreeTateCurve_def, levelThreeTateTarget_def, map_zero, map_one, zero_mul,
    one_mul, add_zero, map_add, map_pow, sub_eq_add_neg, neg_id] at h ⊢
  have hq := levelThreeTateQuotient_equation_relation b₀[b] x₀[b] y₀[b] (tateX_ne_zero b)
  dsimp only at hq
  rw [h, mul_zero] at hq
  linear_combination hq

private noncomputable def tateTargetCoordinateRingPullback (b : F) :
    (levelThreeTateTarget b).toAffine.CoordinateRing →ₐ[F] Src[b] where
  toRingHom := AdjoinRoot.lift (aeval (x₁[b])).toRingHom (y₁[b]) (eval₂_tateTarget_at_quotient b)
  commutes' a := by
    rw [IsScalarTower.algebraMap_apply F F[X] (levelThreeTateTarget b).toAffine.CoordinateRing]
    change AdjoinRoot.lift _ _ _ (AdjoinRoot.of _ (C a)) = _
    rw [AdjoinRoot.lift_of]
    exact aeval_C _ _

private theorem tateTargetCoordinateRingPullback_injective (b : F) :
    Function.Injective (tateTargetCoordinateRingPullback b) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  let W := (levelThreeTateTarget b).toAffine
  let f := tateTargetCoordinateRingPullback b
  obtain ⟨p, q, rfl⟩ := Affine.CoordinateRing.exists_smul_basis_eq z
  have hn : (aeval (x₁[b])) (Algebra.norm F[X] (p • 1 + q • Affine.CoordinateRing.mk W Y)) = 0 := by
    have h := congrArg f (Affine.CoordinateRing.coe_norm_smul_basis (W' := W) p q)
    change f (AdjoinRoot.of _ _) = f (Affine.CoordinateRing.mk W _) at h
    rw [show f (AdjoinRoot.of _ _) = (aeval (x₁[b])) _ from
      AdjoinRoot.lift_of (eval₂_tateTarget_at_quotient b)] at h
    rw [map_mul, map_mul] at h
    have hp : Affine.CoordinateRing.mk W (C p + C q * Y) =
        p • 1 + q • Affine.CoordinateRing.mk W Y := by
      simp only [map_add, map_mul, Affine.CoordinateRing.smul, mul_one]
    change f (p • 1 + q • Affine.CoordinateRing.mk W Y) = 0 at hz
    rw [hp, hz, zero_mul] at h
    exact h
  have hnz := (transcendental_iff_injective.mp (tateTargetX_transcendental b))
    (hn.trans (map_zero _).symm)
  have hdeg := Affine.CoordinateRing.degree_norm_smul_basis (W' := W) p q
  rw [hnz, degree_zero] at hdeg
  have hp : p = 0 := by
    rw [← degree_eq_bot]
    by_contra h
    have hp2 : (2 : ℕ) • p.degree ≠ ⊥ := by
      rw [two_nsmul, WithBot.add_ne_bot]
      exact ⟨h, h⟩
    exact hp2 (le_bot_iff.mp ((le_max_left _ _).trans hdeg.symm.le))
  have hq : q = 0 := by
    rw [← degree_eq_bot]
    by_contra h
    have hq2 : (2 : ℕ) • q.degree + 3 ≠ ⊥ := by
      rw [two_nsmul, WithBot.add_ne_bot, WithBot.add_ne_bot]
      exact ⟨⟨h, h⟩, by decide⟩
    exact hq2 (le_bot_iff.mp ((le_max_right _ _).trans hdeg.symm.le))
  simp [hp, hq]

/-- The Tate isogeny pulls the affine target function field into the affine source function
field. The formulas of the pullback are those of the geometric point quotient. -/
noncomputable def levelThreeTateFunctionFieldPullback (b : F) : Tgt[b] →ₐ[F] Src[b] :=
  IsFractionRing.liftAlgHom (tateTargetCoordinateRingPullback_injective b)

/-- Pullback of the target abscissa by the Tate isogeny. -/
theorem levelThreeTateFunctionFieldPullback_x (b : F) :
    levelThreeTateFunctionFieldPullback b (affineFunctionFieldX (levelThreeTateTarget b)) =
      x₁[b] := by
  rw [affineFunctionFieldX,
    IsScalarTower.algebraMap_apply F[X] (levelThreeTateTarget b).toAffine.CoordinateRing (Tgt[b])]
  change IsFractionRing.lift (tateTargetCoordinateRingPullback_injective b) _ = _
  rw [IsFractionRing.lift_algebraMap]
  exact (AdjoinRoot.lift_of (eval₂_tateTarget_at_quotient b)).trans (aeval_X _)

/-- Pullback of the target ordinate by the Tate isogeny. -/
theorem levelThreeTateFunctionFieldPullback_y (b : F) :
    levelThreeTateFunctionFieldPullback b (affineFunctionFieldY (levelThreeTateTarget b)) =
      y₁[b] := by
  change IsFractionRing.lift (tateTargetCoordinateRingPullback_injective b) _ = _
  rw [affineFunctionFieldY, IsFractionRing.lift_algebraMap]
  exact AdjoinRoot.lift_root (eval₂_tateTarget_at_quotient b)

private theorem tateXEquation_separable {L : Type*} [Field L] [CharP L 2]
    {b u : L} (hb : b ≠ 0) (hub : u ≠ b) : (tateXEquation b u).Separable := by
  have h₂ : (2 : L) = 0 := CharP.cast_eq_zero L 2
  have h₃ : (3 : L) = 1 := by linear_combination h₂
  have hder : derivative (tateXEquation b u) = X ^ 2 + C b := by
    simp [tateXEquation, derivative_pow, derivative_mul, h₂, h₃]
  let c := b * (b - u)
  have hc : c ≠ 0 := mul_ne_zero hb (sub_ne_zero.mpr hub.symm)
  have he : tateXEquation b u - (X + C u) * (X ^ 2 + C b) = C c := by
    dsimp only [tateXEquation, c]
    rw [C_mul, C_sub, C_pow]
    ring
  rw [separable_def, hder]
  refine ⟨C c⁻¹, -(C c⁻¹ * (X + C u)), ?_⟩
  calc
    _ = C c⁻¹ * (tateXEquation b u - (X + C u) * (X ^ 2 + C b)) := by ring
    _ = 1 := by rw [he, ← C_mul, inv_mul_cancel₀ hc, C_1]

omit [CharP F 2] in
private theorem affineFunctionField_adjoin_XY (W : WeierstrassCurve F) :
    IntermediateField.adjoin F ({affineFunctionFieldX W, affineFunctionFieldY W} :
      Set W.toAffine.FunctionField) = ⊤ := by
  let A := W.toAffine.CoordinateRing
  let L := W.toAffine.FunctionField
  let I := IntermediateField.adjoin F ({affineFunctionFieldX W, affineFunctionFieldY W} : Set L)
  let x := affineFunctionFieldX W
  let y := affineFunctionFieldY W
  have hx : x ∈ I := IntermediateField.mem_adjoin_pair_left F x y
  have hy : y ∈ I := IntermediateField.mem_adjoin_pair_right F x y
  have hpol (p : F[X]) : aeval x p ∈ I := by
    change aeval (algebraMap I L (⟨x, hx⟩ : I)) p ∈ I
    rw [aeval_algebraMap_apply, IntermediateField.algebraMap_apply]
    exact (aeval (⟨x, hx⟩ : I) p).property
  have hpoly : (aeval x).toRingHom = algebraMap F[X] L := affineFunctionField_aeval W
  have hall (a : A) : algebraMap A L a ∈ I := by
    obtain ⟨p, q, rfl⟩ := Affine.CoordinateRing.exists_smul_basis_eq a
    simp only [Affine.CoordinateRing.smul, mul_one, map_add, map_mul, AdjoinRoot.mk_C]
    change (algebraMap A L) ((algebraMap F[X] A) p) +
      (algebraMap A L) ((algebraMap F[X] A) q) * y ∈ I
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, ← hpoly]
    exact I.add_mem (hpol p) (I.mul_mem (hpol q) hy)
  apply top_unique
  intro z _
  obtain ⟨a, d, _, rfl⟩ := IsFractionRing.div_surjective A z
  exact I.div_mem (hall a) (hall d)

/-- The inclusion of target rational functions into source rational functions. -/
@[instance_reducible]
noncomputable def levelThreeTateFunctionFieldAlgebra (b : F) : Algebra Tgt[b] Src[b] :=
  (levelThreeTateFunctionFieldPullback b).toRingHom.toAlgebra

private theorem tateFunctionFieldTower (b : F) :
    letI := levelThreeTateFunctionFieldAlgebra b
    IsScalarTower F Tgt[b] Src[b] := by
  let := levelThreeTateFunctionFieldAlgebra b
  exact IsScalarTower.of_algebraMap_eq fun a ↦
    ((levelThreeTateFunctionFieldPullback b).commutes a).symm

private theorem tateField_adjoin_sourceX (b : F) :
    letI := levelThreeTateFunctionFieldAlgebra b
    IntermediateField.adjoin Tgt[b] ({x₀[b]} : Set Src[b]) = ⊤ := by
  let := levelThreeTateFunctionFieldAlgebra b
  let : IsScalarTower F Tgt[b] Src[b] := tateFunctionFieldTower b
  let J := IntermediateField.adjoin Tgt[b] ({x₀[b]} : Set Src[b])
  have hx : x₀[b] ∈ J := IntermediateField.mem_adjoin_simple_self _ _
  have hb : b₀[b] ∈ J := by
    rw [IsScalarTower.algebraMap_apply F Tgt[b] Src[b]]
    exact J.algebraMap_mem _
  have hy₁ : y₁[b] ∈ J := (levelThreeTateFunctionFieldPullback_y b) ▸ J.algebraMap_mem
    (affineFunctionFieldY (levelThreeTateTarget b))
  have hcoeff : 1 + b₀[b] / x₀[b] ^ 2 ≠ 0 := by
    intro he
    have hx' := tateX_ne_zero b
    have hroot : aeval x₀[b] (X ^ 2 + C b : F[X]) = 0 := by
      simp only [map_add, map_pow, aeval_X, aeval_C]
      field_simp at he
      linear_combination he
    have hP : (X ^ 2 + C b : F[X]) ≠ 0 := by
      intro h
      have h₂ := congrArg (fun p : F[X] ↦ p.coeff 2) h
      simp at h₂
    exact affineFunctionFieldX_transcendental (levelThreeTateCurve b) ⟨_, hP, hroot⟩
  have hrecover : y₀[b] = (y₁[b] - b₀[b] / x₀[b] - b₀[b] ^ 3 / x₀[b] ^ 3) /
      (1 + b₀[b] / x₀[b] ^ 2) := by
    rw [levelThreeTateQuotientY_def]
    field_simp
    ring
  have hy : y₀[b] ∈ J := by
    rw [hrecover]
    exact J.div_mem
      (J.sub_mem (J.sub_mem hy₁ (J.div_mem hb hx)) (J.div_mem (J.pow_mem hb 3) (J.pow_mem hx 3)))
      (J.add_mem J.one_mem (J.div_mem hb (J.pow_mem hx 2)))
  have htop := IntermediateField.adjoin_eq_top_of_adjoin_eq_top F
    (E := Tgt[b]) (affineFunctionField_adjoin_XY (levelThreeTateCurve b))
  apply top_unique
  rw [← htop]
  apply IntermediateField.adjoin_le_iff.mpr
  intro a ha
  rcases Set.mem_insert_iff.mp ha with rfl | ha
  · exact hx
  · rw [Set.mem_singleton_iff.mp ha]
    exact hy

private theorem tateXEquation_aeval_over_target (b : F) :
    letI := levelThreeTateFunctionFieldAlgebra b
    aeval x₀[b] (tateXEquation (algebraMap F Tgt[b] b)
      (affineFunctionFieldX (levelThreeTateTarget b))) = 0 := by
  let := levelThreeTateFunctionFieldAlgebra b
  let : IsScalarTower F Tgt[b] Src[b] := tateFunctionFieldTower b
  let : CharP Src[b] 2 := charP_of_injective_algebraMap (algebraMap F Src[b]).injective 2
  simp only [tateXEquation, map_add, map_mul, map_pow, aeval_X, aeval_C,
    ← IsScalarTower.algebraMap_apply F Tgt[b] Src[b]]
  change x₀[b] ^ 3 + levelThreeTateFunctionFieldPullback b
    (affineFunctionFieldX (levelThreeTateTarget b)) * x₀[b] ^ 2 + b₀[b] * x₀[b] + b₀[b] ^ 2 = 0
  rw [levelThreeTateFunctionFieldPullback_x, levelThreeTateQuotientX_def]
  have hx := tateX_ne_zero b
  field_simp
  ring_nf
  reduce_mod_char!

/-- The actual Tate pullback gives a separable extension of function fields when the marked
parameter is nonzero. -/
theorem levelThreeTateFunctionField_isSeparable {b : F} (hb : b ≠ 0) :
    letI := levelThreeTateFunctionFieldAlgebra b
    Algebra.IsSeparable Tgt[b] Src[b] := by
  let := levelThreeTateFunctionFieldAlgebra b
  let : CharP Tgt[b] 2 := charP_of_injective_algebraMap (algebraMap F Tgt[b]).injective 2
  have hb' : algebraMap F Tgt[b] b ≠ 0 := (_root_.map_ne_zero (algebraMap F Tgt[b])).2 hb
  have hX : affineFunctionFieldX (levelThreeTateTarget b) ≠ algebraMap F Tgt[b] b := by
    intro he
    apply affineFunctionFieldX_transcendental (levelThreeTateTarget b)
    rw [he]
    exact isAlgebraic_algebraMap b
  have hx : IsSeparable Tgt[b] x₀[b] := (tateXEquation_separable hb' hX).of_dvd
    (minpoly.dvd _ _ (tateXEquation_aeval_over_target b))
  have htop := tateField_adjoin_sourceX b
  have h : Algebra.IsSeparable Tgt[b] (IntermediateField.adjoin Tgt[b] {x₀[b]}) :=
    (IntermediateField.isSeparable_adjoin_iff_isSeparable _ _).mpr (by simpa only
      [Set.mem_singleton_iff, forall_eq])
  rw [htop] at h
  exact AlgEquiv.Algebra.isSeparable IntermediateField.topEquiv

omit [CharP F 2] in
private theorem tateXEquation_natDegree {K : Type*} [Field K] (b u : K) :
    (tateXEquation b u).natDegree = 3 := by
  dsimp only [tateXEquation]
  compute_degree!

omit [CharP F 2] in
private theorem tateXEquation_irreducible_parameter {b : F} (hb : b ≠ 0) :
    Irreducible (tateXEquation (C b : F[X]) (X : F[X])) := by
  let n : F[X] := X ^ 3 + C b * X + C (b ^ 2)
  have hc : IsCoprime (X : F[X]) n := by
    rw [irreducible_X.coprime_iff_not_dvd, X_dvd_iff]
    simp only [n, coeff_add, coeff_mul_X_zero, coeff_X_pow, coeff_C_zero,
      show (0 : ℕ) ≠ 3 by decide, ite_false, add_zero, zero_add]
    exact pow_ne_zero 2 hb
  have hp : Irreducible (C ((X : F[X]) ^ 2) * X + C n) :=
    irreducible_C_mul_X_add_C (pow_ne_zero 2 X_ne_zero) hc.pow_left.isRelPrime
  have hX : Bivariate.swap (X : F[X][X]) = C X := by
    simp [Bivariate.swap_apply, aevalAeval]
  have h : Bivariate.swap (C ((X : F[X]) ^ 2) * X + C n) =
      tateXEquation (C b : F[X]) (X : F[X]) := by
    simp only [map_add, map_mul, Bivariate.swap_C, hX, map_pow, map_X, n, map_C,
      tateXEquation]
    ring
  rw [← h, MulEquiv.irreducible_iff]
  exact hp

omit [CharP F 2] in
open IntermediateField.algebraAdjoinAdjoin in
private theorem tateXEquation_irreducible_over_adjoin {K : Type*} [Field K] [Algebra F K]
    {u : K} (hu : Transcendental F u) {b : F} (hb : b ≠ 0) :
    let I := IntermediateField.adjoin F ({u} : Set K)
    Irreducible (tateXEquation (algebraMap F I b)
      (⟨u, IntermediateField.mem_adjoin_simple_self F u⟩ : I)) := by
  let I := IntermediateField.adjoin F ({u} : Set K)
  let R := Algebra.adjoin F ({u} : Set K)
  let e := Polynomial.algEquivOfTranscendental F u hu
  let _ := hu.uniqueFactorizationMonoid_adjoin
  let p : R[X] := (tateXEquation (C b : F[X]) (X : F[X])).map e.toRingHom
  have hm : p.Monic := (tateXEquation_monic (C b : F[X]) (X : F[X])).map _
  have hp : Irreducible p := by
    change Irreducible (Polynomial.mapEquiv e.toRingEquiv
      (tateXEquation (C b : F[X]) (X : F[X])))
    rw [MulEquiv.irreducible_iff]
    exact tateXEquation_irreducible_parameter hb
  have he : (algebraMap R I).comp e.toRingHom =
      (aeval (⟨u, IntermediateField.mem_adjoin_simple_self F u⟩ : I)).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro k
      apply Subtype.ext
      change ((e (C k) : R) : K) = ((aeval (⟨u, _⟩ : I) (C k) : I) : K)
      rw [aeval_C, show e (C k) = algebraMap F R k from e.commutes k]
      rfl
    · apply Subtype.ext
      change ((e X : R) : K) = ((aeval (⟨u, _⟩ : I) X : I) : K)
      rw [aeval_X]
      change ((aeval (⟨u, _⟩ : R) X : R) : K) = u
      rw [aeval_X]
  have h := (hm.irreducible_iff_irreducible_map_fraction_map (K := I)).mp hp
  dsimp only [p] at h
  rw [Polynomial.map_map, he] at h
  let U : I := ⟨u, IntermediateField.mem_adjoin_simple_self F u⟩
  have hX : (aeval U).toRingHom (X : F[X]) = U := aeval_X U
  have hC (k : F) : (aeval U).toRingHom (C k) = algebraMap F I k := aeval_C U k
  change Irreducible ((tateXEquation (C b : F[X]) X).map (aeval U).toRingHom) at h
  change Irreducible (tateXEquation (algebraMap F I b) U)
  simpa only [tateXEquation, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C, hX, hC, map_pow] using h

omit [CharP F 2] in
private theorem finrank_bounds_of_monic_aeval {K L : Type*} [Field K] [Field L] [Algebra K L]
    {x : L} (hx : IntermediateField.adjoin K ({x} : Set L) = ⊤)
    {p : K[X]} (hp : p.Monic) (hr : aeval x p = 0) :
    0 < Module.finrank K L ∧ Module.finrank K L ≤ p.natDegree := by
  have hi : IsIntegral K x := ⟨p, hp, hr⟩
  rw [← (IntermediateField.topEquiv (F := K) (E := L)).toLinearEquiv.finrank_eq, ← hx,
    IntermediateField.adjoin.finrank hi]
  exact ⟨minpoly.natDegree_pos hi, natDegree_le_of_dvd (minpoly.dvd _ _ hr) hp.ne_zero⟩

omit [CharP F 2] in
private theorem affineFunctionField_finrank_adjoin_X_bounds (W : WeierstrassCurve F) :
    let L := W.toAffine.FunctionField
    let I := IntermediateField.adjoin F ({affineFunctionFieldX W} : Set L)
    0 < Module.finrank I L ∧ Module.finrank I L ≤ 2 := by
  let L := W.toAffine.FunctionField
  let x := affineFunctionFieldX W
  let y := affineFunctionFieldY W
  let I := IntermediateField.adjoin F ({x} : Set L)
  let X₀ : I := ⟨x, IntermediateField.mem_adjoin_simple_self F x⟩
  let f : I[X] := W.toAffine.polynomial.map (aeval X₀).toRingHom
  have hm : f.Monic := W.toAffine.monic_polynomial.map _
  have hd : f.natDegree = 2 := by
    dsimp only [f]
    rw [W.toAffine.monic_polynomial.natDegree_map, W.toAffine.natDegree_polynomial]
  have hroot : aeval y f = 0 := by
    dsimp only [f]
    rw [aeval_def, eval₂_map]
    rw [show (algebraMap I L).comp (aeval X₀).toRingHom = (aeval x).toRingHom by
      ext a <;> simp [X₀, x, ← IsScalarTower.algebraMap_apply F I L, L]]
    exact affineFunctionField_equation W
  have hadj : IntermediateField.adjoin I ({y} : Set L) = ⊤ := by
    let J := IntermediateField.adjoin I ({y} : Set L)
    change J = ⊤
    apply top_unique
    rw [← IntermediateField.adjoin_eq_top_of_adjoin_eq_top F (E := I)
      (affineFunctionField_adjoin_XY W)]
    apply IntermediateField.adjoin_le_iff.mpr
    intro p hp
    rcases Set.mem_insert_iff.mp hp with rfl | hp
    · exact J.algebraMap_mem X₀
    · rw [Set.mem_singleton_iff.mp hp]
      exact IntermediateField.mem_adjoin_simple_self I y
  simpa only [hd] using finrank_bounds_of_monic_aeval hadj hm hroot

omit [CharP F 2] in
private theorem finrank_adjoin_dvd {K L : Type*} [Field K] [Field L] [Algebra K L] (x : L) :
    Module.finrank K (IntermediateField.adjoin K ({x} : Set L)) ∣ Module.finrank K L := by
  rw [← Module.finrank_mul_finrank K (IntermediateField.adjoin K {x}) L]
  exact dvd_mul_right _ _

set_option maxHeartbeats 900000 in
-- Elaborating the nested field towers and their transported scalar actions takes extra heartbeats.
/-- The extension of the actual source function field over the target via the
Tate quotient pullback has degree exactly three. The cubic in the source
abscissa is already irreducible over the target abscissa field; adjoining the
target ordinate has degree at most two, so cannot remove the factor three. -/
theorem levelThreeTateFunctionField_finrank {b : F} (hb : b ≠ 0) :
    letI := levelThreeTateFunctionFieldAlgebra b
    Module.finrank Tgt[b] Src[b] = 3 := by
  let := levelThreeTateFunctionFieldAlgebra b
  let : IsScalarTower F Tgt[b] Src[b] := tateFunctionFieldTower b
  let t := affineFunctionFieldX (levelThreeTateTarget b)
  let I := IntermediateField.adjoin F ({t} : Set Tgt[b])
  let u : I := ⟨t, IntermediateField.mem_adjoin_simple_self F t⟩
  let : Algebra I Src[b] := Algebra.compHom Src[b] (algebraMap I Tgt[b])
  let hTower : IsScalarTower I Tgt[b] Src[b] := IsScalarTower.of_algebraMap_eq' rfl
  let p := tateXEquation (algebraMap F I b) u
  have hp : Irreducible p :=
    tateXEquation_irreducible_over_adjoin (affineFunctionFieldX_transcendental _) hb
  have hpmap : p.map (algebraMap I Tgt[b]) =
      tateXEquation (algebraMap F Tgt[b] b) t := by
    simp only [p, tateXEquation, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C, map_pow, ← IsScalarTower.algebraMap_apply, u,
      IntermediateField.algebraMap_apply]
  have hr : aeval x₀[b] p = 0 := by
    rw [← @aeval_map_algebraMap I Tgt[b] Src[b] _ _ _ _ _ _ hTower x₀[b] p, hpmap]
    exact tateXEquation_aeval_over_target b
  have hm : p.Monic := tateXEquation_monic _ _
  have hmin := minpoly.eq_of_irreducible_of_monic hp hr hm
  have hI : Module.finrank I (IntermediateField.adjoin I ({x₀[b]} : Set Src[b])) = 3 := by
    rw [IntermediateField.adjoin.finrank (show IsIntegral I x₀[b] from ⟨p, hm, hr⟩), ← hmin]
    exact tateXEquation_natDegree _ _
  have hdiv : 3 ∣ Module.finrank I Src[b] := hI ▸ finrank_adjoin_dvd x₀[b]
  obtain ⟨h₂pos, h₂⟩ := affineFunctionField_finrank_adjoin_X_bounds (levelThreeTateTarget b)
  change 0 < Module.finrank I Tgt[b] at h₂pos
  change Module.finrank I Tgt[b] ≤ 2 at h₂
  obtain ⟨hpos, hfd⟩ := finrank_bounds_of_monic_aeval (tateField_adjoin_sourceX b)
    (tateXEquation_monic _ _) (tateXEquation_aeval_over_target b)
  rw [tateXEquation_natDegree] at hfd
  rw [← Module.finrank_mul_finrank I Tgt[b] Src[b]] at hdiv
  obtain hd | hd := Nat.prime_three.dvd_mul.mp hdiv
  · omega
  · omega

end NewmanParity
