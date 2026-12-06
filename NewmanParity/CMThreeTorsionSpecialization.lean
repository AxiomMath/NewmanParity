import NewmanParity.LevelThreeMarkedReduction
import NewmanParity.EllipticThreeTorsion

/-!
# Specialization on the prime-to-two three-torsion

On good reduction at two, the reduction homomorphism is a bijection on actual
points killed by three. Exact preservation of order proves injectivity, and
both curves have four geometric order-three subgroups. Any commuting
endomorphism specialization therefore also identifies the two eigenspaces.
-/

open IsLocalRing WeierstrassCurve

namespace NewmanParity

section Reduction

variable {L : Type*} [Field L] [DecidableEq L] (A : ValuationSubring L)
  [DecidableEq (ResidueField A)] [CharP (ResidueField A) 2]
variable (W : WeierstrassCurve A) (hΔ : (W.map (residue A)).Δ ≠ 0)

local notation "G" => Affine.Point (toAffine (W.map A.subtype))
local notation "H" => Affine.Point (toAffine (W.map (residue A)))
local notation "f" => reduceHom hΔ

/-- Reduction is injective on actual geometric points killed by three. -/
theorem reduceHom_injOn_threeTorsion : Set.InjOn f {P : G | (3 : ℕ) • P = 0} := by
  intro P hP Q hQ he
  have hD : (3 : ℕ) • (P - Q) = 0 := by rw [nsmul_sub, hP, hQ, sub_self]
  have hf : f (P - Q) = 0 := by rw [map_sub, he, sub_self]
  apply sub_eq_zero.mp
  cases hpq : P - Q with
  | zero => rfl
  | some x y h =>
    have hnon : (Affine.Point.some x y h : G) ≠ 0 := Affine.Point.some_ne_zero h
    let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hord : addOrderOf (Affine.Point.some x y h : G) = 3 :=
      addOrderOf_eq_prime (hpq ▸ hD) hnon
    have hr := addOrderOf_reduceHom_eq_three A W hΔ h hord
    have hzero : f (.some x y h) = 0 := hpq ▸ hf
    rw [hzero, addOrderOf_zero] at hr
    omega

private theorem mem_threeTorsion_of_card_three {K : Type*} [AddCommGroup K]
    (S : AddSubgroup K) (hS : Nat.card S = 3) {P : K} (hP : P ∈ S) : (3 : ℕ) • P = 0 := by
  have hd := S.addOrderOf_dvd_natCard hP
  rw [hS] at hd
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mp hd

/-- Reduction gives a bijection on actual geometric points killed by three. -/
theorem reduceHom_bijOn_threeTorsion [IsAlgClosed L] [IsAlgClosed (ResidueField A)]
    [(W.map A.subtype).IsElliptic] [(W.map (residue A)).IsElliptic] (h3 : (3 : L) ≠ 0) :
    Set.BijOn f {P : G | (3 : ℕ) • P = 0} {P : H | (3 : ℕ) • P = 0} := by
  classical
  have hi := reduceHom_injOn_threeTorsion A W hΔ
  refine ⟨fun P hP ↦ ?_, hi, ?_⟩
  · change (3 : ℕ) • f P = 0
    rw [← map_nsmul, hP, map_zero]
  let U := {S : AddSubgroup G // Nat.card S = 3}
  let V := {S : AddSubgroup H // Nat.card S = 3}
  have hg := card_geometricOrderThreeSubgroups (W.map A.subtype) h3
  have hh := card_geometricOrderThreeSubgroups_charTwo (W.map (residue A))
  have hmap (S : U) : Nat.card (S.val.map f) = 3 := by
    let q (x : S.val) : S.val.map f := ⟨f x, ⟨x, x.property, rfl⟩⟩
    have hq : Function.Bijective q := by
      constructor
      · intro x y hxy
        apply Subtype.ext
        exact hi (mem_threeTorsion_of_card_three S.val S.property x.property)
          (mem_threeTorsion_of_card_three S.val S.property y.property) (congrArg Subtype.val hxy)
      · rintro ⟨y, x, hx, rfl⟩
        exact ⟨⟨x, hx⟩, rfl⟩
    exact (Nat.card_congr (Equiv.ofBijective q hq)).symm.trans S.property
  let m (S : U) : V := ⟨S.val.map f, hmap S⟩
  have hmi : Function.Injective m := by
    intro S T he
    apply Subtype.ext
    ext x
    have h (P Q : U) (hsub : (m P).val ≤ (m Q).val) (hp : x ∈ P.val) : x ∈ Q.val := by
      have hx : f x ∈ (m Q).val := hsub ⟨x, hp, rfl⟩
      obtain ⟨y, hy, heq⟩ := hx
      have heq' := hi (mem_threeTorsion_of_card_three Q.val Q.property hy)
        (mem_threeTorsion_of_card_three P.val P.property hp) heq
      exact heq' ▸ hy
    exact ⟨h S T (he ▸ le_rfl), h T S (he ▸ le_rfl)⟩
  let : Finite U := Nat.finite_of_card_ne_zero (by rw [hg]; decide)
  let : Finite V := Nat.finite_of_card_ne_zero (by rw [hh]; decide)
  have hms : Function.Surjective m := by
    let := Fintype.ofFinite U
    let := Fintype.ofFinite V
    have hc : Fintype.card U = Fintype.card V := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hg, hh]
    exact (Fintype.bijective_iff_injective_and_card m).mpr ⟨hmi, hc⟩ |>.surjective
  intro P hP
  by_cases hP0 : P = 0
  · exact ⟨0, nsmul_zero _, (map_zero f).trans hP0.symm⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let S : V := ⟨AddSubgroup.zmultiples P,
    (Nat.card_zmultiples _).trans (addOrderOf_eq_prime hP hP0)⟩
  obtain ⟨T, hT⟩ := hms S
  have hp : P ∈ (m T).val := hT ▸ AddSubgroup.mem_zmultiples P
  obtain ⟨Q, hQ, hPQ⟩ := hp
  exact ⟨Q, mem_threeTorsion_of_card_three T.val T.property hQ, hPQ⟩

end Reduction

section Eigenspaces

variable {G K : Type*} [AddCommGroup G] [AddCommGroup K]

/-- The eigenspace for an integral eigenvalue, inside the actual additive
three-torsion subgroup. -/
def threeTorsionEigenspace (β : AddMonoid.End G) (m : ℤ) : AddSubgroup G where
  carrier := {P | (3 : ℕ) • P = 0 ∧ β P = m • P}
  zero_mem' := ⟨nsmul_zero _, by rw [map_zero, zsmul_zero]⟩
  add_mem' := by
    rintro P Q ⟨hP, hP'⟩ ⟨hQ, hQ'⟩
    exact ⟨by rw [nsmul_add, hP, hQ, add_zero], by rw [map_add, zsmul_add, hP', hQ']⟩
  neg_mem' := by
    rintro P ⟨hP, hP'⟩
    exact ⟨by rw [smul_neg, hP, neg_zero], by rw [map_neg, zsmul_neg, hP']⟩

@[simp]
theorem mem_threeTorsionEigenspace (β : AddMonoid.End G) (m : ℤ) (P : G) :
    P ∈ threeTorsionEigenspace β m ↔ (3 : ℕ) • P = 0 ∧ β P = m • P := Iff.rfl

/-- A bijection on three-torsion that intertwines the two endomorphisms sends
an actual eigenspace onto the full eigenspace of the same integral eigenvalue. -/
theorem threeTorsionEigenspace_map_of_bijOn (f : G →+ K) (α : AddMonoid.End G)
    (β : AddMonoid.End K) (m : ℤ)
    (hf : Set.BijOn f {P : G | (3 : ℕ) • P = 0} {P : K | (3 : ℕ) • P = 0})
    (hc : ∀ P, f (α P) = β (f P)) :
    (threeTorsionEigenspace α m).map f = threeTorsionEigenspace β m := by
  ext Q
  rw [AddSubgroup.mem_map, mem_threeTorsionEigenspace]
  constructor
  · rintro ⟨P, hp, rfl⟩
    rcases (mem_threeTorsionEigenspace α m P).mp hp with ⟨hp, he⟩
    exact ⟨hf.mapsTo hp, by rw [← hc, he, map_zsmul]⟩
  · rintro ⟨hq, he⟩
    obtain ⟨P, hp, rfl⟩ := hf.surjOn hq
    refine ⟨P, (mem_threeTorsionEigenspace α m P).mpr ⟨hp, ?_⟩, rfl⟩
    apply hf.injOn
    · change (3 : ℕ) • α P = 0
      rw [← map_nsmul, show (3 : ℕ) • P = 0 from hp, map_zero]
    · change (3 : ℕ) • (m • P) = 0
      rw [smul_comm, show (3 : ℕ) • P = 0 from hp, smul_zero]
    · rw [hc, he, map_zsmul]

end Eigenspaces

end NewmanParity
