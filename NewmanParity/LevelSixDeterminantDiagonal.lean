module

public import NewmanParity.LevelSixDeterminantCosets
public import NewmanParity.LevelSixHauptmodulRamification

/-!
# The diagonal product and its local fixed-transform ledger

Each ordinary left coset gives a single difference of actual eta
Hauptmodul values. At a zero, the choices of extended transformation
that move the image point back to the original point are a torsor under
the extended point stabilizer. This counts witnesses, not analytic orders:
ramification and the possibility of an identically zero factor have to
be handled before drawing divisor conclusions.
-/

public section

open Matrix UpperHalfPlane
open scoped MatrixGroups BigOperators

namespace NewmanParity

/-- The difference of Hauptmodul values determined by an ordinary left coset. -/
@[expose] noncomputable def levelSixDeterminantDiagonalFactor {n : ℕ} (hn : 0 < n)
    (c : LevelSixDeterminantCoset n) (z : ℍ) : ℂ :=
  Quotient.liftOn c (fun M : LevelSixDeterminantMatrix n ↦
    levelSixAnalyticJ z - levelSixAnalyticJ (M.realMatrix hn • z)) (by
    rintro M N ⟨g, hg⟩
    change g • N = M at hg
    rw [← hg, N.realMatrix_smul_smul hn g z, ← levelSixGammaPerm_apply,
      levelSixAnalyticJ_invariant (levelSixGammaPerm_mem g)])

/-- The formula on a representative is the actual integral Möbius factor. -/
@[simp] theorem levelSixDeterminantDiagonalFactor_mk {n : ℕ} (hn : 0 < n)
    (M : LevelSixDeterminantMatrix n) (z : ℍ) :
    levelSixDeterminantDiagonalFactor hn (Quotient.mk _ M) z =
      levelSixAnalyticJ z - levelSixAnalyticJ (M.realMatrix hn • z) := rfl

/-- The same factor written using a chosen representative of the left coset. -/
theorem levelSixDeterminantDiagonalFactor_out {n : ℕ} (hn : 0 < n)
    (c : LevelSixDeterminantCoset n) (z : ℍ) :
    levelSixDeterminantDiagonalFactor hn c z = levelSixAnalyticJ z -
      levelSixAnalyticJ ((Quotient.out c).realMatrix hn • z) := by
  conv_lhs => rw [← Quotient.out_eq c]
  rfl

/-- Only factors that are not the zero function survive in the reduced
finite product. This applies also to projective identity factors coming
from nontrivial Atkin–Lehner branches. -/
abbrev LevelSixMovingDeterminantCoset {n : ℕ} (hn : 0 < n) :=
  {c : LevelSixDeterminantCoset n // levelSixDeterminantDiagonalFactor hn c ≠ 0}

/-- The reduced diagonal product, built from every nonzero ordinary
left-coset factor once. Invariance under the extended group is a separate
assertion about the determinant correspondence. -/
noncomputable def levelSixDeterminantDiagonalProduct {n : ℕ} (hn : 0 < n) (z : ℍ) : ℂ := by
  classical
  let : Finite (LevelSixDeterminantCoset n) := finite_levelSixDeterminantCoset hn
  let : Fintype (LevelSixMovingDeterminantCoset hn) := Fintype.ofFinite _
  exact ∏ c : LevelSixMovingDeterminantCoset hn, levelSixDeterminantDiagonalFactor hn c.val z

/-- Extended transformations witnessing that the representative's image
is in the orbit of `z`. Composing these with the original representative
produces the actual projective transforms that fix `z`. -/
abbrev LevelSixDiagonalFixedWitness {n : ℕ} (hn : 0 < n)
    (M : LevelSixDeterminantMatrix n) (z : ℍ) :=
  {g : levelSixProjectiveGroup // g.val (M.realMatrix hn • z) = z}

/-- A factor vanishes exactly when some extended transform moves the
Möbius image point back to the original point. -/
theorem levelSixDeterminantDiagonalFactor_mk_eq_zero_iff {n : ℕ} (hn : 0 < n)
    (M : LevelSixDeterminantMatrix n) (z : ℍ) :
    levelSixDeterminantDiagonalFactor hn (Quotient.mk _ M) z = 0 ↔
      Nonempty (LevelSixDiagonalFixedWitness hn M z) := by
  rw [levelSixDeterminantDiagonalFactor_mk, sub_eq_zero, eq_comm,
    levelSixAnalyticJ_eq_iff_projective]
  exact ⟨fun ⟨g, hg⟩ ↦ ⟨⟨g, hg⟩⟩, fun ⟨⟨g, hg⟩⟩ ↦ ⟨g, hg⟩⟩

/-- Once a witness has been chosen, the full witness set is equivalent to
the extended stabilizer of `z`, by composition with that witness. -/
noncomputable def levelSixDiagonalFixedWitnessEquivStabilizer {n : ℕ} (hn : 0 < n)
    (M : LevelSixDeterminantMatrix n) (z : ℍ) (g₀ : LevelSixDiagonalFixedWitness hn M z) :
    LevelSixDiagonalFixedWitness hn M z ≃ MulAction.stabilizer levelSixProjectiveGroup z where
  toFun g := ⟨g.val * g₀.val⁻¹, by
    change (g.val * g₀.val⁻¹).val z = z
    calc
      _ = ((g.val * g₀.val⁻¹) * g₀.val).val (M.realMatrix hn • z) :=
        congrArg (g.val * g₀.val⁻¹).val g₀.property.symm
      _ = z := by rw [inv_mul_cancel_right]; exact g.property⟩
  invFun h := ⟨h.val * g₀.val, by
    change h.val.val (g₀.val.val (M.realMatrix hn • z)) = z
    rw [g₀.property]
    exact h.property⟩
  left_inv g := Subtype.ext (inv_mul_cancel_right ..)
  right_inv h := Subtype.ext (mul_inv_cancel_right ..)

/-- The witness multiplicity on a vanishing factor is precisely the
extended point-stabilizer cardinality. The equivalence records the group,
so this does not replace its cardinality by one at a ramified point. -/
theorem card_levelSixDiagonalFixedWitness {n : ℕ} (hn : 0 < n)
    (M : LevelSixDeterminantMatrix n) (z : ℍ)
    (h : levelSixDeterminantDiagonalFactor hn (Quotient.mk _ M) z = 0) :
    Nat.card (LevelSixDiagonalFixedWitness hn M z) =
      Nat.card (MulAction.stabilizer levelSixProjectiveGroup z) := by
  obtain ⟨g⟩ := (levelSixDeterminantDiagonalFactor_mk_eq_zero_iff hn M z).mp h
  exact Nat.card_congr (levelSixDiagonalFixedWitnessEquivStabilizer hn M z g)

/-- The witness set is finite, including at nonsplit points. -/
theorem finite_levelSixDiagonalFixedWitness {n : ℕ} (hn : 0 < n)
    (M : LevelSixDeterminantMatrix n) (z : ℍ) : Finite (LevelSixDiagonalFixedWitness hn M z) := by
  classical
  by_cases h : Nonempty (LevelSixDiagonalFixedWitness hn M z)
  · obtain ⟨g⟩ := h
    have hs : Set.Finite {γ : levelSixProjectiveGroup | (γ • ·) '' {z} ∩ {z} |>.Nonempty} :=
      finite_disjoint_inter_image (isCompact_singleton (x := z)) (isCompact_singleton (x := z))
    let : Finite {γ : levelSixProjectiveGroup // ((γ • ·) '' {z} ∩ {z}).Nonempty} := hs
    let f (k : MulAction.stabilizer levelSixProjectiveGroup z) :
        {γ : levelSixProjectiveGroup // ((γ • ·) '' {z} ∩ {z}).Nonempty} :=
      ⟨k.val, ⟨z, ⟨z, Set.mem_singleton z, k.property⟩, Set.mem_singleton z⟩⟩
    have : Finite (MulAction.stabilizer levelSixProjectiveGroup z) :=
      Finite.of_injective f (fun _ _ he ↦ Subtype.ext (congrArg (fun x ↦ x.val) he))
    exact Finite.of_injective _ (levelSixDiagonalFixedWitnessEquivStabilizer hn M z g).injective
  · have := not_nonempty_iff.mp h
    infer_instance

/-- At a split CM point each vanishing factor has exactly one extended
fixed-transform witness. This statement includes imprimitive forms. -/
theorem card_levelSixDiagonalFixedWitness_split {n d : ℕ} (hn : 0 < n)
    (M : LevelSixDeterminantMatrix n) (hd : 0 < d) (hD : d ≡ 23 [MOD 24])
    (Q : LevelSixCMForm d)
    (h : levelSixDeterminantDiagonalFactor hn (Quotient.mk _ M) (Q.point hd) = 0) :
    Nat.card (LevelSixDiagonalFixedWitness hn M (Q.point hd)) = 1 := by
  rw [card_levelSixDiagonalFixedWitness hn M _ h]
  have he : MulAction.stabilizer levelSixProjectiveGroup (Q.point hd) =
      levelSixCMStabilizer hd Q := by
    ext g
    exact (mem_levelSixCMStabilizer_iff hd Q g).symm
  rw [he]
  exact card_levelSixCMStabilizer_split hd hD Q

end NewmanParity
