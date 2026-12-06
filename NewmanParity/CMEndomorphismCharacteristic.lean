import NewmanParity.CMEndomorphismCoordinate
import Theorems.Thm_WeierstrassCurve_Affine_Point_natDegree_parallelogram_law

/-!
# The characteristic polynomial of a geometric ordinary endomorphism

The pinned FLT proof `DualExist` derives the integral characteristic equation
from the coordinate degree, using the geometric parallelogram identity.
Here the coordinate-degree inequality and the degree of `[2]` come from the
explicit ordinary characteristic-two model. We do not use the classification
of elliptic-curve endomorphism rings or general division polynomials.
-/

open Polynomial WeierstrassCurve

namespace NewmanParity.OrdinaryEndomorphismDegree

section Algebra

variable {R : Type*} [Ring R] (q : R → ℤ)
  (para : ∀ a b : R, q (a + b) + q (a - b) = 2 * q a + 2 * q b)
include para

omit para in
theorem eq_quadratic_of_second_diff (f : ℤ → ℤ) (c : ℤ)
    (h : ∀ m : ℤ, f (m + 1) + f (m - 1) = 2 * f m + 2 * c) (m : ℤ) :
    f m = f 0 + m * (f 1 - f 0 - c) + m ^ 2 * c := by
  suffices H : ∀ m : ℤ, f m = f 0 + m * (f 1 - f 0 - c) + m ^ 2 * c ∧
      f (m + 1) = f 0 + (m + 1) * (f 1 - f 0 - c) + (m + 1) ^ 2 * c from (H m).1
  intro m
  induction m using Int.induction_on with
  | zero => refine ⟨by simp, ?_⟩; simp only [zero_add, one_pow, one_mul]; ring
  | succ i ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨h2, ?_⟩
    have hh := h ((i : ℤ) + 1)
    rw [show (i : ℤ) + 1 - 1 = i by ring] at hh
    linear_combination hh - h1 + 2 * h2
  | pred i ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨?_, by rw [show (-(i : ℤ) - 1 + 1) = -i by ring]; exact h1⟩
    have hh := h (-(i : ℤ))
    linear_combination hh - h2 + 2 * h1

theorem q_line (a e : R) (m : ℤ) :
    q (a + (m : R) * e) = q a + m * (q (a + e) - q a - q e) + m ^ 2 * q e := by
  have key := eq_quadratic_of_second_diff (fun m : ℤ => q (a + (m : R) * e)) (q e) ?_ m
  · simpa using key
  · intro m
    have := para (a + (m : R) * e) e
    simp only [Int.cast_add, Int.cast_one, Int.cast_sub]
    rw [show a + ((m : R) + 1) * e = a + (m : R) * e + e by rw [add_mul, one_mul, add_assoc],
      show a + ((m : R) - 1) * e = a + (m : R) * e - e by rw [sub_mul, one_mul, add_sub_assoc]]
    exact this

variable (one : q 1 = 1) (mul : ∀ a b : R, q (a * b) = q a * q b)
include one mul

theorem q_charPoly (φ : R) (n t : ℤ) (hn : q φ = n) (ht : q (1 + φ) = 1 + t + n) :
    q (φ * φ - (t : R) * φ + (n : R)) = 0 := by
  have h1 : q (φ - (t : R)) = n := by
    have hl := q_line q para φ 1 (-t)
    rw [Int.cast_neg, mul_one, ← sub_eq_add_neg, add_comm φ 1, hn, ht, one] at hl
    rw [hl]; ring
  have h2 : q (φ * φ - (t : R) * φ) = n * n := by
    have e : φ * φ - (t : R) * φ = φ * (φ - (t : R)) := by
      rw [mul_sub, (Int.cast_commute t φ).eq]
    rw [e, mul, hn, h1]
  have h3 : q (1 - φ) = 1 - t + n := by
    have := para 1 φ; rw [ht, one, hn] at this; linarith
  have h4 : q (1 - φ * φ) = (1 + t + n) * (1 - t + n) := by
    have e : (1 - φ * φ : R) = (1 + φ) * (1 - φ) := by noncomm_ring
    rw [e, mul, ht, h3]
  have h5 : q (1 + φ * φ) = (n - 1) ^ 2 + t ^ 2 := by
    have := para 1 (φ * φ); rw [h4, mul, hn, one] at this; linear_combination this
  have h6 : q (1 + φ * φ + φ) = (n - 1) ^ 2 + t ^ 2 + n + t * (1 + n) := by
    have hl := q_line q para (1 + φ * φ) φ 2
    have e : (1 + φ * φ + ((2 : ℤ) : R) * φ) = (1 + φ) * (1 + φ) := by
      push_cast
      noncomm_ring
    rw [e, mul, ht, h5, hn] at hl
    linarith
  have h7 : q (1 + φ * φ - (t : R) * φ) = (n - 1) ^ 2 := by
    have hl := q_line q para (1 + φ * φ) φ (-t)
    have e : (1 + φ * φ + ((-t : ℤ) : R) * φ) = 1 + φ * φ - (t : R) * φ := by
      rw [Int.cast_neg, neg_mul, ← sub_eq_add_neg]
    rw [e, h6, h5, hn] at hl
    rw [hl]; ring
  have hl := q_line q para (φ * φ - (t : R) * φ) 1 n
  have he : φ * φ - (t : R) * φ + 1 = 1 + φ * φ - (t : R) * φ := by abel
  rw [mul_one, he, h7, h2, one] at hl
  rw [hl]; ring

end Algebra

section XRep

variable {k : Type*} [Field k] [IsAlgClosed k] (W' : WeierstrassCurve k)

def XRep (α : W'.toAffine.Point → W'.toAffine.Point) (u v : k[X]) : Prop :=
  IsCoprime u v ∧ v.natDegree < u.natDegree ∧ ∃ B : Set k, B.Finite ∧
    ∀ (x y : k) (h : W'.toAffine.Nonsingular x y), x ∉ B →
      ∃ (x' y' : k) (h' : W'.toAffine.Nonsingular x' y'),
        α (.some x y h) = .some x' y' h' ∧ x' * v.eval x = u.eval x

theorem exists_nonsingular [W'.IsElliptic] (x : k) : ∃ y, W'.toAffine.Nonsingular x y := by
  have hdeg : (W'.toAffine.polynomial.map (evalRingHom x)).degree ≠ 0 := by
    rw [Affine.monic_polynomial.degree_map, Affine.degree_polynomial]
    norm_num
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root _ hdeg
  refine ⟨y, (W'.toAffine.equation_iff_nonsingular).mp ?_⟩
  rw [IsRoot.def, map_evalRingHom_eval] at hy
  exact hy

variable {W'}

omit [IsAlgClosed k] in
theorem XRep.ne_zero {α : W'.toAffine.Point → W'.toAffine.Point} {u v : k[X]}
    (h : XRep W' α u v) : u ≠ 0 := by
  rintro rfl
  exact absurd h.2.1 (by simp)

theorem XRep.natDegree_eq [W'.IsElliptic] {α : W'.toAffine.Point → W'.toAffine.Point}
    {u v u' v' : k[X]} (h : XRep W' α u v) (h' : XRep W' α u' v') :
    u.natDegree = u'.natDegree := by
  obtain ⟨huv, hvu, B, hB, hrep⟩ := h
  obtain ⟨huv', hvu', B', hB', hrep'⟩ := h'
  have hpoly : u * v' = u' * v := by
    rw [← sub_eq_zero]
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.Infinite.mono (s := (B ∪ B')ᶜ) ?_ ((hB.union hB').infinite_compl)
    intro x hx
    simp only [Set.mem_compl_iff, Set.mem_union, not_or] at hx
    obtain ⟨y, hy⟩ := exists_nonsingular W' x
    obtain ⟨x₁, y₁, h₁, e₁, r₁⟩ := hrep x y hy hx.1
    obtain ⟨x₂, y₂, h₂, e₂, r₂⟩ := hrep' x y hy hx.2
    rw [e₁] at e₂
    obtain ⟨rfl, -⟩ := (Affine.Point.some.injEq ..).mp e₂
    simp only [Set.mem_ofPred_eq, IsRoot.def, eval_sub, eval_mul]
    linear_combination v.eval x * r₂ - v'.eval x * r₁
  have h0 : u ≠ 0 := XRep.ne_zero ⟨huv, hvu, B, hB, hrep⟩
  have h0' : u' ≠ 0 := XRep.ne_zero ⟨huv', hvu', B', hB', hrep'⟩
  have d1 : u ∣ u' := huv.dvd_of_dvd_mul_right ⟨v', by rw [hpoly]⟩
  have d2 : u' ∣ u := huv'.dvd_of_dvd_mul_right ⟨v, by rw [← hpoly]⟩
  exact le_antisymm (natDegree_le_of_dvd d1 h0') (natDegree_le_of_dvd d2 h0)

theorem XRep.apply_ne_zero [W'.IsElliptic] {α : W'.toAffine.Point → W'.toAffine.Point}
    {u v : k[X]} (h : XRep W' α u v) : ∃ P, α P ≠ 0 := by
  obtain ⟨-, -, B, hB, hrep⟩ := h
  obtain ⟨x, hx⟩ := hB.infinite_compl.nonempty
  obtain ⟨y, hy⟩ := exists_nonsingular W' x
  obtain ⟨x', y', h', e, -⟩ := hrep x y hy hx
  exact ⟨_, by rw [e]; exact Affine.Point.some_ne_zero h'⟩

variable (W')

open Classical in
noncomputable def deg (α : W'.toAffine.Point → W'.toAffine.Point) : ℕ :=
  if h : ∃ uv : k[X] × k[X], XRep W' α uv.1 uv.2 then h.choose.1.natDegree else 0

variable {W'}

theorem deg_eq [W'.IsElliptic] {α : W'.toAffine.Point → W'.toAffine.Point} {u v : k[X]}
    (h : XRep W' α u v) : deg W' α = u.natDegree := by
  classical
  have hex : ∃ uv : k[X] × k[X], XRep W' α uv.1 uv.2 := ⟨(u, v), h⟩
  rw [deg, dite_eq_left hex]
  exact hex.choose_spec.natDegree_eq h

theorem deg_zero_fun [W'.IsElliptic] {α : W'.toAffine.Point → W'.toAffine.Point}
    (hα : ∀ P, α P = 0) : deg W' α = 0 := by
  classical
  rw [deg, dite_eq_right]
  rintro ⟨uv, h⟩
  obtain ⟨P, hP⟩ := h.apply_ne_zero
  exact hP (hα P)

theorem deg_pos [W'.IsElliptic] {α : W'.toAffine.Point → W'.toAffine.Point} {u v : k[X]}
    (h : XRep W' α u v) : 0 < deg W' α := by
  rw [deg_eq h]; exact lt_of_le_of_lt (Nat.zero_le _) h.2.1

omit [IsAlgClosed k] in
theorem xRep_id : XRep W' id X 1 :=
  ⟨isCoprime_one_right, by simp, ∅, Set.finite_empty,
    fun x y h _ ↦ ⟨x, y, h, rfl, by simp⟩⟩

omit [IsAlgClosed k] in
theorem XRep.neg {α : W'.toAffine.Point → W'.toAffine.Point} {u v : k[X]} (h : XRep W' α u v) :
    XRep W' (fun P => -α P) u v := by
  obtain ⟨huv, hvu, B, hB, hrep⟩ := h
  refine ⟨huv, hvu, B, hB, fun x y hxy hx => ?_⟩
  obtain ⟨x', y', h', e, r⟩ := hrep x y hxy hx
  exact ⟨x', W'.toAffine.negY x' y', (Affine.nonsingular_neg ..).mpr h',
    by change -α (.some x y hxy) = _; rw [e]; rfl, r⟩

theorem XRep.comp {α β : W'.toAffine.Point → W'.toAffine.Point} {u v s t : k[X]}
    (hα : XRep W' α u v) (hβ : XRep W' β s t) :
    ∃ U V : k[X], XRep W' (β ∘ α) U V ∧ U.natDegree = u.natDegree * s.natDegree := by
  obtain ⟨huv, hvu, B, hB, hrepα⟩ := hα
  obtain ⟨hst, hts, B', hB', hrepβ⟩ := hβ
  obtain ⟨U, V, B'', hUV, hVU, hdeg, hB'', hrep⟩ :=
    WeierstrassCurve.exists_xCoord_rep_comp W' W' W' α β huv hvu hB hrepα hst hts hB' hrepβ
  exact ⟨U, V, ⟨hUV, hVU, B'', hB'', hrep⟩, hdeg⟩

end XRep

section EndRing

variable {k : Type*} [Field k] [IsAlgClosed k] [DecidableEq k] [CharP k 2]
variable (a : k) [(twoReductionModel a).IsElliptic]
local notation "W" => twoReductionModel a

abbrev Pt := (W).toAffine.Point

theorem exists_xRep (ha : a ≠ 0) {φ : AddMonoid.End (Pt a)}
    (hφ : φ ∈ rationalEndSubring k W) (hφ0 : φ ≠ 0) : ∃ u v : k[X], XRep W φ u v := by
  have hmem := rationalEndSubring_mem_rationalHomSet W hφ
  obtain ⟨u, v, B, huv, hB, hrep⟩ :=
    WeierstrassCurve.exists_xCoord_rep_of_mem_rationalHomSet k W W hmem hφ0
  exact ⟨u, v, huv, twoReductionModel_coord_natDegree_lt a ha φ huv hB hrep, B, hB, hrep⟩

noncomputable def d (φ : AddMonoid.End (Pt a)) : ℤ := deg W φ

omit [CharP k 2] in
theorem d_zero : d a 0 = 0 := by
  have h : deg W (⇑(0 : AddMonoid.End (Pt a))) = 0 := deg_zero_fun (fun _ ↦ rfl)
  exact congrArg Int.ofNat h

theorem d_eq_zero (ha : a ≠ 0) {φ : AddMonoid.End (Pt a)} (hφ : φ ∈ rationalEndSubring k W)
    (h : d a φ = 0) : φ = 0 := by
  by_contra hφ0
  obtain ⟨u, v, hr⟩ := exists_xRep a ha hφ hφ0
  have := deg_pos hr
  simp [d] at h; omega

omit [CharP k 2] in
theorem d_one : d a 1 = 1 := by
  have : XRep W ((1 : AddMonoid.End (Pt a)) : Pt a → Pt a) X 1 := by
    rw [AddMonoid.End.coe_one]; exact xRep_id
  simp only [d, deg_eq this, natDegree_X, Nat.cast_one]

theorem d_neg (ha : a ≠ 0) (φ : AddMonoid.End (Pt a)) (hφ : φ ∈ rationalEndSubring k W) :
    d a (-φ) = d a φ := by
  by_cases hφ0 : φ = 0
  · rw [hφ0, neg_zero]
  obtain ⟨u, v, hr⟩ := exists_xRep a ha hφ hφ0
  have hn : XRep W ((-φ : AddMonoid.End (Pt a)) : Pt a → Pt a) u v := hr.neg
  simp only [d, deg_eq hr, deg_eq hn]

theorem d_mul (ha : a ≠ 0) (φ ψ : AddMonoid.End (Pt a)) (hφ : φ ∈ rationalEndSubring k W)
    (hψ : ψ ∈ rationalEndSubring k W) : d a (φ * ψ) = d a φ * d a ψ := by
  by_cases hφ0 : φ = 0
  · rw [hφ0, zero_mul, d_zero, zero_mul]
  by_cases hψ0 : ψ = 0
  · rw [hψ0, mul_zero, d_zero, mul_zero]
  obtain ⟨u, v, hrφ⟩ := exists_xRep a ha hφ hφ0
  obtain ⟨s, t, hrψ⟩ := exists_xRep a ha hψ hψ0
  obtain ⟨U, V, hr, hdeg⟩ := hrψ.comp hrφ
  have hr' : XRep W ((φ * ψ : AddMonoid.End (Pt a)) : Pt a → Pt a) U V := by
    rw [AddMonoid.End.coe_mul]; exact hr
  simp only [d, deg_eq hr', deg_eq hrφ, deg_eq hrψ, hdeg]
  push_cast; ring

theorem d_two : d a 2 = 4 := by
  let p := (twoPowerXPolys a 1).1
  let q := (twoPowerXPolys a 1).2
  have hdeg := twoPowerXPolys_degrees a 1
  have h2 : XRep W ((2 : AddMonoid.End (Pt a)) : Pt a → Pt a) p q := by
    refine ⟨twoPowerXPolys_coprime a 1, ?_, {x | q.IsRoot x},
      finite_setOfPred_isRoot (twoPowerXPolys_den_ne_zero a 1), fun x y h hx ↦ ?_⟩
    · exact hdeg.1 ▸ hdeg.2
    change q.eval x ≠ 0 at hx
    obtain ⟨_, y', h', he⟩ := (twoPowerXPolys_apply a 1 h).resolve_left fun hr ↦ hx hr.1
    refine ⟨p.eval x / q.eval x, y', h', ?_, div_mul_cancel₀ _ hx⟩
    change ((2 : ℕ) : AddMonoid.End (Pt a)) _ = _
    rw [AddMonoid.End.natCast_apply]
    simpa only [pow_one] using he
  rw [d, deg_eq h2]
  exact_mod_cast hdeg.1

theorem d_para (ha : a ≠ 0) (φ ψ : AddMonoid.End (Pt a)) (hφ : φ ∈ rationalEndSubring k W)
    (hψ : ψ ∈ rationalEndSubring k W) :
    d a (φ + ψ) + d a (φ - ψ) = 2 * d a φ + 2 * d a ψ := by
  by_cases hφ0 : φ = 0
  · rw [hφ0, zero_add, zero_sub, d_zero, d_neg a ha ψ hψ]; ring
  by_cases hψ0 : ψ = 0
  · rw [hψ0, add_zero, sub_zero, d_zero]; ring
  by_cases hp0 : φ + ψ = 0
  · have hψe : ψ = -φ := (neg_eq_of_add_eq_zero_right hp0).symm
    rw [hp0, hψe, sub_neg_eq_add, ← two_mul φ, d_mul a ha 2 φ (ofNat_mem _ 2) hφ, d_two a,
      d_neg a ha φ hφ, d_zero]; ring
  by_cases hm0 : φ - ψ = 0
  · have hψe : ψ = φ := (sub_eq_zero.mp hm0).symm
    rw [hm0, hψe, ← two_mul φ, d_mul a ha 2 φ (ofNat_mem _ 2) hφ, d_two a, d_zero]; ring
  obtain ⟨u, v, hrφ⟩ := exists_xRep a ha hφ hφ0
  obtain ⟨s, t, hrψ⟩ := exists_xRep a ha hψ hψ0
  obtain ⟨u₁, v₁, hrp⟩ := exists_xRep a ha (add_mem hφ hψ) hp0
  obtain ⟨u₂, v₂, hrm⟩ := exists_xRep a ha (sub_mem hφ hψ) hm0
  have hPlus : d a (φ + ψ) = (u₁.natDegree : ℤ) := congrArg Int.ofNat (deg_eq hrp)
  have hMinus : d a (φ - ψ) = (u₂.natDegree : ℤ) := congrArg Int.ofNat (deg_eq hrm)
  have h₁ : d a φ = (u.natDegree : ℤ) := congrArg Int.ofNat (deg_eq hrφ)
  have h₂ : d a ψ = (s.natDegree : ℤ) := congrArg Int.ofNat (deg_eq hrψ)
  rw [hPlus, hMinus, h₁, h₂]
  obtain ⟨huv, hvu, B, hB, hrepφ⟩ := hrφ
  obtain ⟨hst, hts, B', hB', hrepψ⟩ := hrψ
  obtain ⟨huv₁, hvu₁, B₁, hB₁, hrepp⟩ := hrp
  obtain ⟨huv₂, hvu₂, B₂, hB₂, hrepm⟩ := hrm
  have hv0 : ∀ {u v : k[X]}, IsCoprime u v → v.natDegree < u.natDegree → v ≠ 0 := by
    rintro u v huv hvu rfl
    have := natDegree_eq_zero_of_isUnit (isCoprime_zero_right.mp huv)
    omega
  have key := Affine.Point.natDegree_parallelogram_law W
    ((hB.union hB').union (hB₁.union hB₂)) huv hst huv₁ huv₂
    (XRep.ne_zero ⟨huv, hvu, B, hB, hrepφ⟩) (hv0 huv hvu) (hv0 hst hts) (hv0 huv₁ hvu₁)
    (hv0 huv₂ hvu₂) hvu.le hts ?_
  · have := key.2.2.1; zify at this; linear_combination this
  intro x hx
  simp only [Set.mem_union, not_or] at hx
  obtain ⟨y, hy⟩ := exists_nonsingular W x
  obtain ⟨xa, ya, ha, ea, ra⟩ := hrepφ x y hy hx.1.1
  obtain ⟨xb, yb, hb, eb, rb⟩ := hrepψ x y hy hx.1.2
  obtain ⟨xp, yp, hp, ep, rp⟩ := hrepp x y hy hx.2.1
  obtain ⟨xm, ym, hm, em, rm⟩ := hrepm x y hy hx.2.2
  refine ⟨xa, ya, xb, yb, xp, yp, xm, ym, ha, hb, hp, hm, ?_, ?_, ra, rb, rp, rm⟩
  · rw [← ea, ← eb, ← ep]; rfl
  · rw [← ea, ← eb, ← em]; rfl

end EndRing

end NewmanParity.OrdinaryEndomorphismDegree

namespace NewmanParity

/-- Every geometric endomorphism of this good ordinary model satisfies a
monic integral polynomial of degree two. -/
theorem twoReductionModel_rationalEndSubring_charpoly {k : Type*} [Field k]
    [IsAlgClosed k] [DecidableEq k] [CharP k 2] (a : k) (ha : a ≠ 0)
    [(twoReductionModel a).IsElliptic] (φ : rationalEndSubring k (twoReductionModel a)) :
    ∃ t n : ℤ, φ * φ - (t : rationalEndSubring k (twoReductionModel a)) * φ +
      (n : rationalEndSubring k (twoReductionModel a)) = 0 := by
  let S := rationalEndSubring k (twoReductionModel a)
  let q : S → ℤ := fun x => OrdinaryEndomorphismDegree.d a x.val
  have para : ∀ x y : S, q (x + y) + q (x - y) = 2 * q x + 2 * q y :=
    fun x y => OrdinaryEndomorphismDegree.d_para a ha x.val y.val x.property y.property
  have one : q 1 = 1 := OrdinaryEndomorphismDegree.d_one a
  have mul : ∀ x y : S, q (x * y) = q x * q y :=
    fun x y => OrdinaryEndomorphismDegree.d_mul a ha x.val y.val x.property y.property
  let n := q φ
  let t := q (1 + φ) - 1 - n
  refine ⟨t, n, Subtype.ext ?_⟩
  have hchar := OrdinaryEndomorphismDegree.q_charPoly q para one mul φ n t rfl (by dsimp [t]; ring)
  exact OrdinaryEndomorphismDegree.d_eq_zero a ha
    (SetLike.coe_mem (φ * φ - (t : S) * φ + (n : S))) hchar

end NewmanParity
