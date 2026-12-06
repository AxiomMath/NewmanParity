import NewmanParity.CMEndomorphismOrder
import Theorems.Thm_WeierstrassCurve_neg_mem_rationalHomSet

/-!
# Commutativity on the ordinary model in characteristic two

The nonzero geometric two-torsion point is unique. Surjective doubling lifts
it to compatible generators of the cyclic subgroups of two-power torsion.
Endomorphisms commute on each of these subgroups. Since a nonzero rational
map has finite kernel, the commutator vanishes on the whole point group.
-/

open WeierstrassCurve

namespace NewmanParity

private theorem exists_twoPower_generator {G : Type*} [AddCommGroup G]
    (T : G)
    (huniq : ∀ P : G, (2 : ℕ) • P = 0 → P = 0 ∨ P = T)
    (hsurj : Function.Surjective fun P : G ↦ (2 : ℕ) • P) (n : ℕ) :
    ∃ P : G, (2 ^ n : ℕ) • P = T ∧
      ∀ Q : G, (2 ^ (n + 1) : ℕ) • Q = 0 → Q ∈ AddSubgroup.zmultiples P := by
  induction n with
  | zero =>
    refine ⟨T, by simp, fun Q hQ ↦ ?_⟩
    rcases huniq Q (by simpa using hQ) with rfl | rfl
    · exact zero_mem _
    · exact AddSubgroup.mem_zmultiples _
  | succ n ih =>
    obtain ⟨P, hP, hp⟩ := ih
    obtain ⟨P', hP'⟩ := hsurj P
    change (2 : ℕ) • P' = P at hP'
    have he : (2 ^ (n + 1) : ℕ) • P' = T := by
      rw [pow_succ, mul_smul, hP', hP]
    refine ⟨P', he, fun Q hQ ↦ ?_⟩
    have h₂Q : (2 ^ (n + 1) : ℕ) • ((2 : ℕ) • Q) = 0 := by
      rwa [← mul_smul, ← pow_succ]
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp (hp _ h₂Q)
    have hz : (2 : ℕ) • (Q - m • P') = 0 := by
      have hcomm : (2 : ℕ) • (m • P') = m • ((2 : ℕ) • P') :=
        map_zsmul (2 • AddMonoidHom.id G) m P'
      rw [nsmul_sub, hcomm, hP', hm, sub_self]
    have hmem : Q - m • P' ∈ AddSubgroup.zmultiples P' := by
      rcases huniq _ hz with hh | hh
      · rw [hh]; exact zero_mem _
      · rw [hh, ← he]
        exact nsmul_mem (AddSubgroup.mem_zmultiples P') _
    have := add_mem hmem (zsmul_mem (AddSubgroup.mem_zmultiples P') m)
    simpa using this

private theorem comm_of_twoPower_torsion {G : Type*} [AddCommGroup G]
    (T : G) (hT0 : T ≠ 0) (hT : (2 : ℕ) • T = 0)
    (huniq : ∀ P : G, (2 : ℕ) • P = 0 → P = 0 ∨ P = T)
    (hsurj : Function.Surjective fun P : G ↦ (2 : ℕ) • P)
    (f g : AddMonoid.End G)
    (hfinite : f * g - g * f ≠ 0 → {P | (f * g - g * f) P = 0}.Finite) : f * g = g * f := by
  choose P hP hp using exists_twoPower_generator T huniq hsurj
  have hn (n : ℕ) : (2 ^ (n + 1) : ℕ) • P n = 0 := by
    rw [pow_succ', mul_smul, hP, hT]
  have hinj : Function.Injective P := by
    apply Function.Injective.of_lt_imp_ne
    intro i j hij he
    obtain ⟨c, hc⟩ : (2 ^ (i + 1) : ℕ) ∣ 2 ^ j := pow_dvd_pow _ hij
    exact hT0 (by rw [← hP j, ← he, hc, mul_comm, mul_smul, hn, nsmul_zero])
  by_contra hf
  have hfin := hfinite (sub_ne_zero.mpr hf)
  have hmem (n : ℕ) : (f * g - g * f) (P n) = 0 := by
    have he (u : AddMonoid.End G) : (2 ^ (n + 1) : ℕ) • u (P n) = 0 := by
      rw [← map_nsmul, hn, map_zero]
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp (hp n _ (he f))
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (hp n _ (he g))
    change f (g (P n)) - g (f (P n)) = 0
    rw [← hk, ← hm, map_zsmul, map_zsmul, ← hm, ← hk,
      ← mul_zsmul, ← mul_zsmul, mul_comm k, sub_self]
  exact (Set.infinite_range_of_injective hinj).not_finite
    (hfin.subset (Set.range_subset_iff.mpr hmem))

/-- Every element of the generated rational endomorphism ring is rationally
represented: the generating set is already closed under ring operations. -/
theorem rationalEndSubring_mem_rationalHomSet {k : Type*} [Field k]
    [DecidableEq k] [IsAlgClosed k] (W : WeierstrassCurve k) [W.IsElliptic]
    {u : AddMonoid.End W.toAffine.Point} (hu : u ∈ rationalEndSubring k W) :
    u ∈ rationalHomSet k W W := by
  let S : Subring (AddMonoid.End W.toAffine.Point) := {
    carrier := rationalHomSet k W W
    zero_mem' := zero_mem_rationalHomSet k W W
    one_mem' := id_mem_rationalHomSet k W
    add_mem' := add_mem_rationalHomSet k W W
    mul_mem' h₁ h₂ := comp_mem_rationalHomSet k W W W h₂ h₁
    neg_mem' := neg_mem_rationalHomSet k W W }
  have h : rationalEndSubring k W ≤ S := Subring.closure_le.mpr (fun _ h ↦ h)
  exact h hu

open P2MW.S_WeierstrassCurve_surjective_of_mem_rationalHomSet.WeierstrassCurve.RationalSurj in
private theorem rationalHomSet_finite_kernel {k : Type*} [Field k] [DecidableEq k]
    (W : WeierstrassCurve k) {u : AddMonoid.End W.toAffine.Point}
    (hu : u ∈ rationalHomSet k W W) (h : u ≠ 0) : {P | u P = 0}.Finite := by
  rcases hu.resolve_left h with ⟨p, q, r, s, B, hB, hp⟩
  exact (finite_not_good W hB).subset
    (ker_subset_not_good (k := k) (W₁ := W) (W₂ := W) (α := u)
      (nX := p) (dX := q) (nY := r) (dY := s) hp)

/-- An affine point is killed by doubling exactly when its ordinate equals that of its inverse. -/
theorem two_nsmul_some_eq_zero_iff {k : Type*} [Field k] [DecidableEq k]
    (W : WeierstrassCurve k) {x y : k} (h : W.toAffine.Nonsingular x y) :
    (2 : ℕ) • (Affine.Point.some x y h : W.toAffine.Point) = 0 ↔ W.toAffine.negY x y = y := by
  rw [two_nsmul, add_eq_zero_iff_eq_neg, Affine.Point.neg_some, Affine.Point.some.injEq]
  exact ⟨fun H ↦ H.2.symm, fun H ↦ ⟨rfl, H.symm⟩⟩

/-- If the parameter is nonzero, the good model `y²+a xy+y=x³` in characteristic
two has exactly one nonidentity geometric point killed by doubling. -/
theorem twoReductionModel_two_torsion {k : Type*} [Field k] [DecidableEq k]
    [IsAlgClosed k] [CharP k 2] (a : k) (ha : a ≠ 0) [(twoReductionModel a).IsElliptic] :
    ∃ T : (twoReductionModel a).toAffine.Point,
      T ≠ 0 ∧ (2 : ℕ) • T = 0 ∧
      ∀ P : (twoReductionModel a).toAffine.Point, (2 : ℕ) • P = 0 → P = 0 ∨ P = T := by
  let W := twoReductionModel a
  have htwo : (2 : k) = 0 := CharP.cast_eq_zero k 2
  have hone : a * a⁻¹ = 1 := mul_inv_cancel₀ ha
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq ((a⁻¹) ^ 3) (n := 2) (by decide)
  have hns : W.toAffine.Nonsingular a⁻¹ b := by
    apply Affine.equation_iff_nonsingular.mp
    simp only [Affine.equation_iff, twoReductionModel, W, toAffine, zero_mul, add_zero]
    linear_combination hb + b * hone + b * htwo
  let T : W.toAffine.Point := .some a⁻¹ b hns
  have hT : (2 : ℕ) • T = 0 := by
    rw [two_nsmul_some_eq_zero_iff]
    simp only [Affine.negY, W, twoReductionModel, toAffine]
    linear_combination -hone - (b + 1) * htwo
  refine ⟨T, Affine.Point.some_ne_zero hns, hT, ?_⟩
  rintro (_ | ⟨x, y, h⟩) hp
  · exact Or.inl rfl
  · apply Or.inr
    change (Affine.Point.some x y h : W.toAffine.Point) = T
    rw [two_nsmul_some_eq_zero_iff] at hp
    have hx : x = a⁻¹ := by
      apply mul_left_cancel₀ ha
      rw [hone]
      simp only [Affine.negY, twoReductionModel, toAffine] at hp
      linear_combination -hp + (-y - 1) * htwo
    subst x
    have hy := h.1
    simp only [Affine.equation_iff, twoReductionModel, toAffine, zero_mul, add_zero] at hy
    have hs : (y - b) ^ 2 = 0 := by
      linear_combination hy - hb - y * hone + (b ^ 2 - y * (1 + b)) * htwo
    obtain rfl := sub_eq_zero.mp ((sq_eq_zero_iff).mp hs)
    rfl

/-- Doubling is surjective on the characteristic-two good model, including
on its geometric points when the parameter vanishes. -/
theorem twoReductionModel_two_nsmul_surjective {k : Type*} [Field k] [DecidableEq k]
    [IsAlgClosed k] [CharP k 2] (a : k) [(twoReductionModel a).IsElliptic] :
    Function.Surjective fun P : (twoReductionModel a).toAffine.Point ↦ (2 : ℕ) • P := by
  let W := twoReductionModel a
  have hns : W.toAffine.Nonsingular 0 0 := by
    apply Affine.equation_iff_nonsingular.mp
    simp [Affine.equation_iff, W, twoReductionModel, toAffine]
  have hm : (2 : AddMonoid.End W.toAffine.Point) ≠ 0 := by
    intro hf
    have hal : (2 : ℕ) • (Affine.Point.some 0 0 hns : W.toAffine.Point) = 0 :=
      DFunLike.congr_fun hf _
    rw [two_nsmul_some_eq_zero_iff] at hal
    simp [Affine.negY, W, twoReductionModel, toAffine] at hal

  exact surjective_of_mem_rationalHomSet k
      (rationalEndSubring_mem_rationalHomSet W (ofNat_mem (rationalEndSubring k W) 2)) hm

open P2MW.S_WeierstrassCurve_surjective_of_mem_rationalHomSet.WeierstrassCurve.RationalSurj in
/-- There are affine points killed by a power of two outside every finite set
of exceptional abscissae of the ordinary characteristic-two model. -/
theorem twoReductionModel_exists_twoPower_torsion_outside {k : Type*} [Field k] [DecidableEq k]
    [IsAlgClosed k] [CharP k 2] (a : k) (ha : a ≠ 0) [(twoReductionModel a).IsElliptic]
    {B : Set k} (hB : B.Finite) :
    ∃ (n : ℕ) (x y : k) (h : (twoReductionModel a).toAffine.Nonsingular x y),
      x ∉ B ∧ (2 ^ n : ℕ) • Affine.Point.some x y h = 0 := by
  let W := twoReductionModel a
  obtain ⟨T, hT₀, hT, hu⟩ := twoReductionModel_two_torsion a ha
  choose P hP hcyc using exists_twoPower_generator T hu (twoReductionModel_two_nsmul_surjective a)
  have hn (n : ℕ) : (2 ^ (n + 1) : ℕ) • P n = 0 := by
    rw [pow_succ', mul_smul, hP, hT]
  have hinj : Function.Injective P := by
    apply Function.Injective.of_lt_imp_ne
    intro i j hij he
    obtain ⟨c, hc⟩ : (2 ^ (i + 1) : ℕ) ∣ 2 ^ j := pow_dvd_pow _ hij
    exact hT₀ (by rw [← hP j, ← he, hc, mul_comm, mul_smul, hn, nsmul_zero])
  by_contra! hex
  apply (Set.infinite_range_of_injective hinj).not_finite
  refine (finite_not_good W hB).subset ?_
  rintro R ⟨n, rfl⟩ ⟨x, y, h, he, hx⟩
  have he' := congrArg (fun Q : W.toAffine.Point ↦ (2 ^ (n + 1) : ℕ) • Q) he
  exact hex (n + 1) x y h hx (he'.symm.trans (hn n))

/-- In characteristic two with nonzero parameter, all rational endomorphisms
of the good model commute. This conclusion refers to geometric points over the
algebraically closed ground field. -/
theorem twoReductionModel_rationalEndSubring_mul_comm {k : Type*} [Field k] [DecidableEq k]
    [IsAlgClosed k] [CharP k 2] (a : k) (ha : a ≠ 0) [(twoReductionModel a).IsElliptic]
    (f g : rationalEndSubring k (twoReductionModel a)) : f * g = g * f := by
  let W := twoReductionModel a
  obtain ⟨T, hT₀, hT, hu⟩ := twoReductionModel_two_torsion a ha
  have hs := twoReductionModel_two_nsmul_surjective a
  apply Subtype.ext
  exact comm_of_twoPower_torsion T hT₀ hT hu hs f.val g.val fun hn ↦
    rationalHomSet_finite_kernel W
      (rationalEndSubring_mem_rationalHomSet W (f * g - g * f).property) hn

/-- Nonzero rational self-maps of an elliptic curve over an algebraically closed
field are surjective, so composing two such maps cannot give zero. -/
theorem rationalEndSubring_mul_eq_zero {k : Type*} [Field k] [DecidableEq k] [IsAlgClosed k]
    (W : WeierstrassCurve k) [W.IsElliptic] (f g : rationalEndSubring k W) :
    f * g = 0 ↔ f = 0 ∨ g = 0 := by
  constructor
  · intro h
    by_cases hg : g = 0
    · exact Or.inr hg
    · refine Or.inl (Subtype.ext ?_)
      have hg' : g.val ≠ 0 := fun hz ↦ hg (Subtype.ext hz)
      have hs := surjective_of_mem_rationalHomSet k
        (rationalEndSubring_mem_rationalHomSet W g.property) hg'
      ext P
      obtain ⟨Q, rfl⟩ := hs P
      exact DFunLike.congr_fun (congrArg Subtype.val h) Q
  · rintro (rfl | rfl) <;> simp

end NewmanParity
