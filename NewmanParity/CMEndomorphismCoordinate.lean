import NewmanParity.CMOrdinaryDoubling
import Theorems.Thm_WeierstrassCurve_exists_xCoord_rep_comp
import Theorems.Thm_WeierstrassCurve_exists_xCoord_rep_of_mem_rationalHomSet

/-!
# Degree at infinity of the actual ordinary endomorphism coordinate

A nonzero rational endomorphism of the ordinary characteristic-two good model
has a pole at infinity in its coprime `x`-representation. We specialize the
argument of the pinned FLT `natDegree_lt_of_torsion` to multiplication by
powers of two; the iterated doubling recurrence replaces the general division
polynomials.
-/

open WeierstrassCurve Polynomial
open P2MW.S_WeierstrassCurve_exists_xCoord_rep_comp.WeierstrassCurve.XRepComp
open P2MW.S_WeierstrassCurve_surjective_of_mem_rationalHomSet.WeierstrassCurve.RationalSurj

namespace NewmanParity

section

variable {k : Type*} [Field k] [IsAlgClosed k]

private theorem coprime_eval_ne_zero {p q : k[X]} (h : IsCoprime p q) {x : k}
    (hq : q.eval x = 0) : p.eval x ≠ 0 := by
  obtain ⟨a, b, hab⟩ := h
  intro hp
  have := congrArg (eval x) hab
  simp [eval_add, eval_mul, hp, hq] at this

end

section

variable {k : Type*} [Field k] [IsAlgClosed k] [CharP k 2] [DecidableEq k]
variable (a : k) [(twoReductionModel a).IsElliptic]
local notation "W" => twoReductionModel a

/-- A coprime rational expression for the nonzero geometric endomorphism's
x-coordinate has a pole at infinity. -/
theorem twoReductionModel_coord_natDegree_lt (ha : a ≠ 0)
    (α : AddMonoid.End (W).toAffine.Point) {u v : k[X]} {B : Set k}
    (huv : IsCoprime u v) (hB : B.Finite)
    (hα : ∀ (x y : k) (h : (W).toAffine.Nonsingular x y), x ∉ B →
      ∃ (x' y' : k) (h' : (W).toAffine.Nonsingular x' y'),
        α (.some x y h) = .some x' y' h' ∧ x' * v.eval x = u.eval x) :
    v.natDegree < u.natDegree := by
  obtain ⟨n, e, yT, hT, he, hne⟩ := twoReductionModel_exists_twoPower_torsion_outside a ha hB
  set P := (twoPowerXPolys a n).1
  set Q := (twoPowerXPolys a n).2
  set N := 4 ^ n
  set M := max u.natDegree v.natDegree
  have hP : P.natDegree = N := (twoPowerXPolys_degrees a n).1
  have hQ : Q.natDegree < N := (twoPowerXPolys_degrees a n).2
  have hcop : IsCoprime P Q := twoPowerXPolys_coprime a n
  have hQ0 : Q ≠ 0 := twoPowerXPolys_den_ne_zero a n
  have hcoord {x y : k} (h : (W).toAffine.Nonsingular x y) :
      (Q.eval x = 0 ∧ (2 ^ n : ℕ) • Affine.Point.some x y h = 0) ∨
      (Q.eval x ≠ 0 ∧ ∃ y' h',
        (2 ^ n : ℕ) • Affine.Point.some x y h =
          Affine.Point.some (P.eval x / Q.eval x) y' h') :=
    twoPowerXPolys_apply a n h
  have hroot {x y : k} (h : (W).toAffine.Nonsingular x y)
      (hz : (2 ^ n : ℕ) • Affine.Point.some x y h = 0) : Q.eval x = 0 := by
    rcases hcoord h with h₁ | ⟨_, _, hh, h₂⟩
    · exact h₁.1
    · exact (Affine.Point.some_ne_zero hh (h₂.symm.trans hz)).elim
  set L := hom M P Q u * hom N u v Q with hL
  set R := hom M P Q v * hom N u v P with hR
  set S : Set k := B ∪ {x | Q.eval x = 0} ∪ ⋃ b ∈ B, {x | (P - C b * Q).eval x = 0}
  have hSfin : S.Finite := by
    refine (hB.union (finite_setOfPred_isRoot hQ0)).union (hB.biUnion fun b _ => ?_)
    refine finite_setOfPred_isRoot ?_
    have hlt : (C b * Q).natDegree < P.natDegree :=
      (natDegree_C_mul_le b Q).trans_lt (hP ▸ hQ)
    intro h0
    have hdeg := natDegree_sub_eq_left_of_natDegree_lt hlt
    rw [h0, natDegree_zero, hP] at hdeg
    exact absurd hdeg.symm (by positivity)
  have hLR : L = R := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine hSfin.infinite_compl.mono fun x hx => ?_
    simp only [S, Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion,
      not_or, not_exists] at hx
    obtain ⟨⟨hxB, hxQ⟩, hxP⟩ := hx
    obtain ⟨y, hy⟩ := exists_nonsingular (k := k) W x
    obtain ⟨x', y', h', hαx, hx'⟩ := hα x y hy hxB
    obtain ⟨_, y₂, hy₂, hnP⟩ := (hcoord hy).resolve_left fun h => hxQ h.1
    let z := P.eval x / Q.eval x
    have hzB : z ∉ B := by
      intro hzB
      apply hxP z hzB
      rw [eval_sub, eval_mul, eval_C, show z * Q.eval x = P.eval x by exact div_mul_cancel₀ _ hxQ,
        sub_self]
    obtain ⟨x'', y'', h'', hαz, hx''⟩ := hα z y₂ hy₂ hzB
    have hnQ : (2 ^ n : ℕ) • Affine.Point.some x' y' h' = Affine.Point.some x'' y'' h'' := by
      rw [← hαx, ← map_nsmul, hnP, hαz]
    have hQx' : Q.eval x' ≠ 0 := by
      intro hz'
      have hh := ((hcoord h').resolve_right fun h => h.1 hz').2
      exact Affine.Point.some_ne_zero h'' (hnQ.symm.trans hh)
    obtain ⟨_, y₃, h₃, hnQ'⟩ := (hcoord h').resolve_left fun h => hQx' h.1
    rw [hnQ] at hnQ'
    have hx''eq : x'' = P.eval x' / Q.eval x' := (Affine.Point.some.inj hnQ').1
    have key : u.eval z * Q.eval x' = P.eval x' * v.eval z := by
      rw [← hx'', hx''eq, div_mul_eq_mul_div, div_mul_cancel₀ _ hQx']
    have hzx : z * Q.eval x = P.eval x := div_mul_cancel₀ _ hxQ
    change L.eval x = R.eval x
    rw [hL, hR, eval_mul, eval_mul, eval_hom (le_max_left _ _) hzx, eval_hom hQ.le hx',
      eval_hom (le_max_right _ _) hzx, eval_hom hP.le hx']
    linear_combination (Q.eval x) ^ M * (v.eval x) ^ N * key
  have hQe : Q.eval e = 0 := hroot hT hne
  have hPe : P.eval e ≠ 0 := coprime_eval_ne_zero hcop hQe
  obtain ⟨x', y', h', hαT, hx'⟩ := hα e yT hT he
  have hve : v.eval e ≠ 0 := by
    intro hv
    have hu : u.eval e = 0 := by rw [← hx', hv, mul_zero]
    exact coprime_eval_ne_zero huv hv hu
  have hQe' : Q.eval x' = 0 := hroot h' (by rw [← hαT, ← map_nsmul, hne, map_zero])
  have hPe' : P.eval x' ≠ 0 := coprime_eval_ne_zero hcop hQe'
  have hLe : L.eval e = 0 := by rw [hL, eval_mul, eval_hom hQ.le hx', hQe', mul_zero, mul_zero]
  have hRe : R.eval e = v.coeff M * (P.eval e) ^ M * ((v.eval e) ^ N * P.eval x') := by
    rw [hR, eval_mul, eval_hom_of_root v hQe, eval_hom hP.le hx']
  have hcoeff : v.coeff M = 0 := by
    rw [hLR, hRe] at hLe
    simpa [hPe, hve, hPe'] using hLe
  by_contra! hle
  have hv0 : v ≠ 0 := by rintro rfl; simp at hve
  rw [show M = v.natDegree from max_eq_right hle, coeff_natDegree, leadingCoeff_eq_zero] at hcoeff
  exact hv0 hcoeff

end

end NewmanParity
