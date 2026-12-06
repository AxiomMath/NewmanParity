module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
public import Mathlib.Basic.Complex.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A model adapted to reduction in characteristic two

For an integral invariant `j`, take the equation `Y² + a X Y + Y = X³`, where
`a` is a root of `(a⁴ - 24a)³ - j(a³ - 27)`. The parameter is again integral.
If the discriminant `a³ - 27` vanished in a residue field of characteristic two,
then `c₄ = 3a` there would be nonzero, contradicting the parameter equation.
-/

public section

namespace NewmanParity

open Polynomial WeierstrassCurve

/-- The integral parameter family `Y² + a X Y + Y = X³`. -/
def twoReductionModel {R : Type*} [CommRing R] (a : R) : WeierstrassCurve R :=
  ⟨a, 0, 1, 0, 0⟩

theorem twoReductionModel_c₄ {R : Type*} [CommRing R] (a : R) :
    (twoReductionModel a).c₄ = a ^ 4 - 24 * a := by
  unfold twoReductionModel WeierstrassCurve.c₄ WeierstrassCurve.b₂ WeierstrassCurve.b₄
  dsimp only
  ring

theorem twoReductionModel_Δ {R : Type*} [CommRing R] (a : R) :
    (twoReductionModel a).Δ = a ^ 3 - 27 := by
  unfold twoReductionModel WeierstrassCurve.Δ WeierstrassCurve.b₂ WeierstrassCurve.b₄
    WeierstrassCurve.b₆ WeierstrassCurve.b₈
  dsimp only
  ring

private theorem twoReductionModel_elliptic {F : Type*} [Field F] (h3 : (3 : F) ≠ 0)
    (a j : F) (h : (twoReductionModel a).c₄ ^ 3 = j * (twoReductionModel a).Δ) :
    (twoReductionModel a).IsElliptic := by
  rw [twoReductionModel_c₄, twoReductionModel_Δ] at h
  rw [isElliptic_iff, isUnit_iff_ne_zero, twoReductionModel_Δ]
  intro hz
  have ha : a ^ 3 = 27 := sub_eq_zero.mp hz
  have ha0 : a ≠ 0 := by
    intro h0
    have h27 : (27 : F) ≠ 0 := by convert pow_ne_zero 3 h3 using 1; norm_num
    apply h27
    simpa [h0] using ha.symm
  rw [hz, mul_zero] at h
  have hc : a ^ 4 - 24 * a = (3 : F) * a := by linear_combination a * ha
  exact pow_ne_zero 3 (mul_ne_zero h3 ha0) (hc ▸ h)

/-- The parameter equation persists under reduction and guarantees a smooth residue
curve in characteristic two. -/
theorem twoReductionModel_map_elliptic {R F : Type*} [CommRing R] [Field F] [CharP F 2]
    (ρ : R →+* F) (a j : R)
    (h : (twoReductionModel a).c₄ ^ 3 = j * (twoReductionModel a).Δ) :
    ((twoReductionModel a).map ρ).IsElliptic := by
  have ht : (twoReductionModel a).map ρ = twoReductionModel (ρ a) := by
    ext <;> simp [twoReductionModel]
  rw [ht]
  have h2 : (2 : F) = 0 := by exact_mod_cast (CharP.cast_eq_zero F 2)
  have h3 : (3 : F) ≠ 0 := by
    rw [show (3 : F) = 1 by linear_combination h2]
    exact one_ne_zero
  apply twoReductionModel_elliptic h3 (ρ a) (ρ j)
  rw [← ht, map_c₄, map_Δ, ← map_pow, ← map_mul, h]

/-- Every complex algebraic-integer invariant has an integral parameter for the
family, and the resulting elliptic curve has precisely that invariant. -/
theorem exists_twoReductionModel_of_isIntegral (j : ℂ) (hj : IsIntegral ℤ j) :
    ∃ a : ℂ, IsIntegral ℤ a ∧
      ∃ _ : (twoReductionModel a).IsElliptic, (twoReductionModel a).j = j := by
  let R := integralClosure ℤ ℂ
  let J : R := ⟨j, hj⟩
  let p : Polynomial R := (X ^ 4 - C 24 * X) ^ 3 - C J * (X ^ 3 - C 27)
  have hp : p.Monic := by dsimp only [p]; monicity!
  have hd : p.degree ≠ 0 := by
    have hdeg : p.natDegree = 12 := by dsimp only [p]; compute_degree!
    rw [Polynomial.degree_eq_natDegree hp.ne_zero, hdeg]
    decide
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_aeval_eq_zero_of_injective ℂ Subtype.val_injective p hd
  have hai : IsIntegral ℤ a := isIntegral_trans a (show IsIntegral R a from ⟨p, hp, ha⟩)
  have h : (twoReductionModel a).c₄ ^ 3 = j * (twoReductionModel a).Δ := by
    rw [twoReductionModel_c₄, twoReductionModel_Δ, ← sub_eq_zero]
    have h24 : ((24 : R) : ℂ) = 24 := map_ofNat (algebraMap R ℂ) 24
    have h27 : ((27 : R) : ℂ) = 27 := map_ofNat (algebraMap R ℂ) 27
    simpa [p, J, h24, h27] using ha
  let : (twoReductionModel a).IsElliptic := twoReductionModel_elliptic (by norm_num) a j h
  refine ⟨a, hai, inferInstance, ?_⟩
  rw [WeierstrassCurve.j_eq, ← div_eq_inv_mul,
    div_eq_iff (isUnit_iff_ne_zero.mp (twoReductionModel a).isUnit_Δ), h]

end NewmanParity
