module

public import Mathlib.Data.ZMod.QuotientGroup
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Counting sublattices of bounded index in `ℤ²`

A sublattice of index at most `N` has a triangular basis `(a, 0), (b, c)`
with `a, c` positive, `b < a`, and `a * c ≤ N`. It is encoded by the pair
`(a - 1, a * (c - 1) + b)` in `Fin N × Fin N`.
-/

public section

namespace NewmanParity

private theorem exists_zmultiples_nat (H : AddSubgroup ℤ) :
    ∃ a : ℕ, H = AddSubgroup.zmultiples (a : ℤ) := by
  obtain ⟨g, hg⟩ := H.isAddCyclic_iff_exists_zmultiples_eq_top.mp (AddSubgroup.isAddCyclic H)
  exact ⟨g.natAbs, hg.symm.trans (Int.zmultiples_natAbs g).symm⟩

private theorem index_eq_index_comap_mul_index_map (H : AddSubgroup (ℤ × ℤ)) :
    H.index = (H.comap (AddMonoidHom.inl ℤ ℤ)).index * (H.map (AddMonoidHom.snd ℤ ℤ)).index := by
  let f : ℤ × ℤ →+ ℤ := AddMonoidHom.snd ℤ ℤ
  let i : ℤ →+ ℤ × ℤ := AddMonoidHom.inl ℤ ℤ
  have hf : Function.Surjective f := fun y ↦ ⟨(0, y), rfl⟩
  have hker : f.ker = i.range := by
    apply AddSubgroup.ext
    rintro ⟨x, y⟩
    change y = 0 ↔ ∃ z : ℤ, (z, 0) = (x, y)
    constructor
    · rintro rfl
      exact ⟨x, rfl⟩
    · rintro ⟨z, h⟩
      exact (congrArg Prod.snd h).symm
  change H.index = (H.comap i).index * (H.map f).index
  have hmap : (H.map f).index = (H ⊔ f.ker).index := by
    rw [H.index_map f, AddMonoidHom.range_eq_top.mpr hf, AddSubgroup.index_top, mul_one]
  have hcomap : (H.comap i).index = H.relIndex (H ⊔ f.ker) := by
    rw [AddSubgroup.index_comap, ← hker, AddSubgroup.relIndex_sup_left f.ker H]
  rw [hmap, hcomap]
  exact (AddSubgroup.relIndex_mul_index (H := H) (K := H ⊔ f.ker) le_sup_left).symm

private theorem exists_lattice_basis (H : AddSubgroup (ℤ × ℤ)) (hH : 0 < H.index) :
    ∃ a b c : ℕ, 0 < a ∧ b < a ∧ 0 < c ∧ H.index = a * c ∧
      ∀ z : ℤ × ℤ, z ∈ H ↔ ∃ j k : ℤ, z = (j • ((a : ℤ), 0) + k • ((b : ℤ), (c : ℤ))) := by
  obtain ⟨a, ha⟩ := exists_zmultiples_nat (H.comap (AddMonoidHom.inl ℤ ℤ))
  obtain ⟨c, hc⟩ := exists_zmultiples_nat (H.map (AddMonoidHom.snd ℤ ℤ))
  have hindex : H.index = a * c := by
    rw [index_eq_index_comap_mul_index_map, ha, hc, Int.index_zmultiples, Int.index_zmultiples]
    simp
  have hpos : 0 < a ∧ 0 < c := by
    have hn : a * c ≠ 0 := by rw [← hindex]; exact hH.ne'
    exact ⟨Nat.pos_of_ne_zero fun h ↦ hn (by simp [h]),
      Nat.pos_of_ne_zero fun h ↦ hn (by simp [h])⟩
  have ha_mem : ((a : ℤ), (0 : ℤ)) ∈ H := by
    change (a : ℤ) ∈ H.comap (AddMonoidHom.inl ℤ ℤ)
    rw [ha, Int.mem_zmultiples_iff]
  have hc_mem : (c : ℤ) ∈ H.map (AddMonoidHom.snd ℤ ℤ) := by
    rw [hc, Int.mem_zmultiples_iff]
  obtain ⟨⟨b₀, c₀⟩, hbc, hc₀⟩ := hc_mem
  change c₀ = (c : ℤ) at hc₀
  subst c₀
  let b := (b₀ % (a : ℤ)).toNat
  have hapos : 0 < (a : ℤ) := by exact_mod_cast hpos.1
  have hb_cast : (b : ℤ) = b₀ % (a : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hapos.ne')
  have hb_lt : b < a := by
    exact_mod_cast (show (b : ℤ) < (a : ℤ) by rw [hb_cast]; exact Int.emod_lt_of_pos _ hapos)
  have hb_mem : ((b : ℤ), (c : ℤ)) ∈ H := by
    convert H.sub_mem hbc (H.zsmul_mem ha_mem (b₀ / (a : ℤ))) using 1
    apply Prod.ext
    · simp [hb_cast, Int.emod_def, mul_comm]
    · simp
  refine ⟨a, b, c, hpos.1, hb_lt, hpos.2, hindex, ?_⟩
  rintro ⟨x, y⟩
  constructor
  · intro hz
    have hy : y ∈ AddSubgroup.zmultiples (c : ℤ) := by
      rw [← hc]
      exact ⟨(x, y), hz, rfl⟩
    obtain ⟨k, hk⟩ := Int.mem_zmultiples_iff.mp hy
    have hd : (x, y) - k • ((b : ℤ), (c : ℤ)) ∈ H := H.sub_mem hz (H.zsmul_mem hb_mem k)
    have hx : x - k * (b : ℤ) ∈ H.comap (AddMonoidHom.inl ℤ ℤ) := by
      change (x - k * (b : ℤ), (0 : ℤ)) ∈ H
      convert hd using 1
      apply Prod.ext <;> simp [hk, mul_comm]
    rw [ha, Int.mem_zmultiples_iff] at hx
    obtain ⟨j, hj⟩ := hx
    refine ⟨j, k, Prod.ext ?_ ?_⟩
    · change x = j * (a : ℤ) + k * (b : ℤ)
      simpa only [mul_comm (a : ℤ) j] using eq_add_of_sub_eq hj
    · simp [hk, mul_comm]
  · rintro ⟨j, k, h⟩
    rw [h]
    exact H.add_mem (H.zsmul_mem ha_mem j) (H.zsmul_mem hb_mem k)

/-- Triangular coordinates encode every subgroup of `ℤ²` of positive index at most `N`
by a distinct pair in `Fin N × Fin N`. -/
noncomputable def latticeIndexEmbedding (N : ℕ) :
    {H : AddSubgroup (ℤ × ℤ) // 0 < H.index ∧ H.index ≤ N} ↪ Fin N × Fin N := by
  classical
  let T := {H : AddSubgroup (ℤ × ℤ) // 0 < H.index ∧ H.index ≤ N}
  choose a b c ha hb hc hi hmem using fun H : T ↦ exists_lattice_basis H.1 H.2.1
  have haN (H : T) : a H ≤ N := calc
    a H = a H * 1 := (Nat.mul_one _).symm
    _ ≤ a H * c H := Nat.mul_le_mul_left _ (hc H)
    _ ≤ N := hi H ▸ H.2.2
  have hcode (H : T) : a H * (c H - 1) + b H < N := by
    calc
      a H * (c H - 1) + b H < a H * (c H - 1) + a H := Nat.add_lt_add_left (hb H) _
      _ = a H * c H := by
        rw [← Nat.mul_succ]
        congr 1
        have := hc H
        omega
      _ ≤ N := hi H ▸ H.2.2
  let code (H : T) : Fin N × Fin N :=
    (⟨a H - 1, by have := haN H; have := ha H; omega⟩, ⟨_, hcode H⟩)
  have hinj : Function.Injective code := by
    intro H J he
    have hea : a H = a J := by
      have h₁ : a H - 1 = a J - 1 := congrArg (fun p : Fin N × Fin N ↦ p.1.val) he
      have := ha H
      have := ha J
      omega
    have h₂ : a H * (c H - 1) + b H = a J * (c J - 1) + b J :=
      congrArg (fun p : Fin N × Fin N ↦ p.2.val) he
    have heb : b H = b J := by
      have hm := congrArg (· % a H) h₂
      rw [← hea, Nat.mul_add_mod, Nat.mul_add_mod,
        Nat.mod_eq_of_lt (hb H), Nat.mod_eq_of_lt (hea ▸ hb J)] at hm
      exact hm
    have hec : c H = c J := by
      rw [← hea, ← heb, Nat.add_left_inj] at h₂
      have ht : c H - 1 = c J - 1 := Nat.eq_of_mul_eq_mul_left (ha H) h₂
      have := hc H
      have := hc J
      omega
    exact Subtype.ext (AddSubgroup.ext fun z ↦ by rw [hmem, hmem, hea, heb, hec])
  exact ⟨code, hinj⟩

/-- The number of subgroups of `ℤ²` of positive index at most `N` is at most `N²`. -/
theorem lattice_card_index_le (N : ℕ) :
    Nat.card {H : AddSubgroup (ℤ × ℤ) // 0 < H.index ∧ H.index ≤ N} ≤ N ^ 2 := by
  simpa [Nat.card_prod, pow_two] using
    Nat.card_le_card_of_injective (latticeIndexEmbedding N) (latticeIndexEmbedding N).injective

end NewmanParity
