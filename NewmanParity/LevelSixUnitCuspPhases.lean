module

public import NewmanParity.LevelSixUnitDeterminants
public import NewmanParity.LevelSixUnitTraceCounts
import all NewmanParity.LevelSixCuspIndex
import all NewmanParity.LevelSixCuspRepresentatives
import all NewmanParity.LevelSixHauptmodulCusps
import all NewmanParity.EtaCusps
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.BigOperators.Intervals
import all Mathlib.Logic.Equiv.Fin.Basic

/-!
# Exact cusp phases of the trace-unit correspondence

For the width `w` chart, the two bounded translation coordinates
combine to a single phase `k=b+jd` modulo `wd`. At each prime dividing
`w` the trace condition excludes the zero residue of `k`. For a prime
not dividing `w`, it excludes exactly the blocks where that prime
simultaneously divides the two determinant factors.
-/

public section

open Matrix ModularGroup
open scoped MatrixGroups BigOperators

namespace NewmanParity

private def cuspTopLeft (i : Fin 4) : ℤ := ![1,0,1,1] i

private theorem cuspTranslate_apply₀₀ (p : Fin 4 × Fin 6) :
    cuspTranslate p 0 0 = cuspTopLeft p.1 := by decide +revert

/-- The single phase indexing the cusp chart of an actual Hermite representative. -/
@[expose] def LevelSixDeterminantCuspData.phase {n : ℕ} (x : LevelSixDeterminantCuspData n) : ℕ :=
  x.b + x.cusp.val.2.val * x.d

private theorem LevelSixDeterminantCuspData.phase_lt {n : ℕ} (x : LevelSixDeterminantCuspData n) :
    x.phase < x.cusp.width * x.d := by
  have hj : x.cusp.val.2.val + 1 ≤ x.cusp.width := x.cusp.property
  have h := Nat.mul_le_mul_right x.d hj
  rw [Nat.add_mul, Nat.one_mul] at h
  have hb := x.b_lt_d
  unfold LevelSixDeterminantCuspData.phase
  omega

private theorem cuspRepresentative_trace {n : ℕ} (x : LevelSixDeterminantCuspData n) :
    x.representative.matrix 0 0 + x.representative.matrix 1 1 =
      cuspTopLeft x.cusp.val.1 * (x.a : ℤ) + cuspBottomLeft x.cusp.val.1 * (x.phase : ℤ) +
      cuspBottomRight x.cusp.val.1 * (x.d : ℤ) := by
  simp [LevelSixDeterminantCuspData.representative, Matrix.mul_apply, Fin.sum_univ_two]
  change cuspTranslate x.cusp.val 0 0 * (x.a : ℤ) +
    (cuspTranslate x.cusp.val 1 0 * (x.b : ℤ) + cuspTranslate x.cusp.val 1 1 * (x.d : ℤ)) = _
  rw [cuspTranslate_apply₀₀, cuspTranslate_apply₁₀, cuspTranslate_apply₁₁]
  push_cast [LevelSixDeterminantCuspData.phase]
  ring

private abbrev phaseAllowed (i : Fin 4) (a d : ℕ) : Prop :=
  ((2 ∣ a ∧ 2 ∣ d) → 2 ∣ levelSixCuspWidth i) ∧
    ((3 ∣ a ∧ 3 ∣ d) → 3 ∣ levelSixCuspWidth i)

private theorem coprime_width_iff (i : Fin 4) (k : ℕ) :
    Nat.Coprime (k % levelSixCuspWidth i) (levelSixCuspWidth i) ↔
      ¬ (2 ∣ levelSixCuspWidth i ∧ 2 ∣ k) ∧ ¬ (3 ∣ levelSixCuspWidth i ∧ 3 ∣ k) := by
  have h₁ (j : Fin 6) : Nat.Coprime (j.val % levelSixCuspWidth i) (levelSixCuspWidth i) ↔
      ¬ (2 ∣ levelSixCuspWidth i ∧ 2 ∣ j.val) ∧ ¬ (3 ∣ levelSixCuspWidth i ∧ 3 ∣ j.val) := by
    decide +revert
  let j : Fin 6 := ⟨k % 6, Nat.mod_lt _ (by decide)⟩
  change _ ↔ _
  simpa only [j, Nat.mod_mod_of_dvd _ (levelSixCuspWidth_dvd i), Nat.dvd_iff_mod_eq_zero,
    Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 6), Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 6)] using h₁ j

private theorem phaseAllowed_iff (i : Fin 4) (a d : ℕ) :
    phaseAllowed i a d ↔ Nat.gcd (Nat.gcd a d) 6 ∣ levelSixCuspWidth i := by
  let g := Nat.gcd (Nat.gcd a d) 6
  have hg₆ : g ∣ 6 := Nat.gcd_dvd_right _ _
  have hg₂ : 2 ∣ g ↔ 2 ∣ a ∧ 2 ∣ d := by
    simp [g, Nat.dvd_gcd_iff]
  have hg₃ : 3 ∣ g ↔ 3 ∣ a ∧ 3 ∣ d := by
    simp [g, Nat.dvd_gcd_iff]
  have h (x : Fin 7) (i : Fin 4) : x.val ∣ 6 → (
      (((2 ∣ x.val) → 2 ∣ levelSixCuspWidth i) ∧
      ((3 ∣ x.val) → 3 ∣ levelSixCuspWidth i)) ↔ x.val ∣ levelSixCuspWidth i) := by
    decide +revert
  have hg : g < 7 := Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hg₆)
  simpa only [hg₂, hg₃, phaseAllowed] using h ⟨g, hg⟩ i hg₆

private theorem goodPhase_zmod (i : Fin 4) (a d k : Fin 6) :
    6 ∣ a.val * d.val → levelSixCuspWidth i ∣ a.val →
    (IsUnit ((cuspTopLeft i : ZMod 6) * (a.val : ZMod 6) +
      (cuspBottomLeft i : ZMod 6) * (k.val : ZMod 6) + (cuspBottomRight i : ZMod 6) * d.val) ↔
    phaseAllowed i a.val d.val ∧ Nat.Coprime (k.val % levelSixCuspWidth i) (levelSixCuspWidth i)) := by
  unfold phaseAllowed
  fin_cases i <;> decide +revert

private theorem mod_six_dvd_mul_mod_six (a d : ℕ) (h : 6 ∣ a * d) : 6 ∣ (a % 6) * (d % 6) := by
  simpa only [Nat.dvd_iff_mod_eq_zero, ← Nat.mul_mod] using h

private theorem natCast_mod_six (a : ℕ) : ((a % 6 : ℕ) : ZMod 6) = (a : ZMod 6) := by
  rw [ZMod.natCast_eq_natCast_iff]
  exact Nat.mod_mod _ _

/-- The trace-unit test on a genuine cusp representative separates into
its determinant block condition and exactly the unit phases of its width. -/
theorem LevelSixDeterminantCuspData.traceUnit_iff {n : ℕ} (hn : 6 ∣ n)
    (x : LevelSixDeterminantCuspData n) :
    x.representative.traceUnit ↔
      Nat.gcd (Nat.gcd x.a x.d) 6 ∣ x.cusp.width ∧
      Nat.Coprime (x.phase % x.cusp.width) x.cusp.width := by
  let i := x.cusp.val.1
  have hwa : levelSixCuspWidth i ∣ x.a % 6 := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.mod_mod_of_dvd _ (levelSixCuspWidth_dvd i),
      ← Nat.dvd_iff_mod_eq_zero]
    exact x.width_dvd_a
  have hn' : 6 ∣ x.a * x.d := by rw [x.det_eq]; exact hn
  have h := goodPhase_zmod i ⟨x.a % 6, Nat.mod_lt _ (by decide)⟩
    ⟨x.d % 6, Nat.mod_lt _ (by decide)⟩ ⟨x.phase % 6, Nat.mod_lt _ (by decide)⟩
    (mod_six_dvd_mul_mod_six _ _ hn') hwa
  have ha (k : ℕ) : phaseAllowed i (k % 6) (x.d % 6) ↔ phaseAllowed i k x.d := by
    simp only [phaseAllowed, Nat.dvd_iff_mod_eq_zero,
      Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 6), Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 6)]
  rw [LevelSixDeterminantMatrix.traceUnit, cuspRepresentative_trace]
  push_cast
  change IsUnit ((cuspTopLeft i : ZMod 6) * x.a + (cuspBottomLeft i : ZMod 6) * x.phase +
    (cuspBottomRight i : ZMod 6) * x.d) ↔
    Nat.gcd (Nat.gcd x.a x.d) 6 ∣ levelSixCuspWidth i ∧
      Nat.Coprime (x.phase % levelSixCuspWidth i) (levelSixCuspWidth i)
  rw [← phaseAllowed_iff]
  simpa only [natCast_mod_six, ha, Nat.mod_mod_of_dvd _ (levelSixCuspWidth_dvd i)] using h

/-- Cusp data for the genuine trace-unit cosets with a fixed target cusp. -/
abbrev LevelSixUnitCuspFiber (n : ℕ) (i : Fin 4) :=
  {x : LevelSixDeterminantCuspData n // x.cusp.val.1 = i ∧ x.representative.traceUnit}

private theorem block_mem {n w a d : ℕ} (hn : 0 < n) :
    (a, d) ∈ levelSixUnitBlockPairs n w ↔
      a * d = n ∧ w ∣ a ∧ Nat.gcd (Nat.gcd a d) 6 ∣ w := by
  rw [levelSixUnitBlockPairs, Finset.mem_filter]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, h⟩⟩
  · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd hn ⟨d, h.1.symm⟩))
  · exact Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Nat.le_of_dvd hn ⟨a, h.1.symm.trans (Nat.mul_comm _ _)⟩))

private abbrev UnitPhase (w d : ℕ) := {k : Fin (w * d) // Nat.Coprime (k.val % w) w}

private theorem finProdFinEquiv_phase {d w : ℕ} (j : Fin w) (b : Fin d) :
    (finProdFinEquiv (j,b)).val = b.val + j.val * d := by
  change b.val + d * j.val = b.val + j.val * d
  rw [mul_comm d]

private noncomputable def unitCuspPhaseEquiv {n : ℕ} (hn : 0 < n) (h6 : 6 ∣ n) (i : Fin 4) :
    LevelSixUnitCuspFiber n i ≃
      (Σ ad : levelSixUnitBlockPairs n (levelSixCuspWidth i),
        UnitPhase (levelSixCuspWidth i) ad.val.2) := by
  let w := levelSixCuspWidth i
  let s := levelSixUnitBlockPairs n w
  let f (x : LevelSixUnitCuspFiber n i) : Σ ad : s, UnitPhase w ad.val.2 := by
    have hw : x.val.cusp.width = w := congrArg levelSixCuspWidth x.property.1
    have hu := (x.val.traceUnit_iff h6).mp x.property.2
    rw [hw] at hu
    refine ⟨⟨(x.val.a, x.val.d), (block_mem hn).mpr
      ⟨x.val.det_eq, hw ▸ x.val.width_dvd_a, hu.1⟩⟩, ⟨⟨x.val.phase, ?_⟩, hu.2⟩⟩
    simpa only [hw] using x.val.phase_lt
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro x y he
    have hA := congrArg (fun v : Σ ad : s, UnitPhase w ad.val.2 ↦ v.1.val.1) he
    have hD := congrArg (fun v : Σ ad : s, UnitPhase w ad.val.2 ↦ v.1.val.2) he
    have hK := congrArg (fun v : Σ ad : s, UnitPhase w ad.val.2 ↦ v.2.val.val) he
    change x.val.a = y.val.a at hA
    change x.val.d = y.val.d at hD
    change x.val.phase = y.val.phase at hK
    have hd : 0 < x.val.d := Nat.zero_lt_of_lt x.val.b_lt_d
    have hJ : x.val.cusp.val.2 = y.val.cusp.val.2 := by
      apply Fin.ext
      unfold LevelSixDeterminantCuspData.phase at hK
      replace hK := congrArg (· / x.val.d) hK
      rw [← hD, Nat.add_mul_div_right _ _ hd, Nat.add_mul_div_right _ _ hd,
        Nat.div_eq_of_lt x.val.b_lt_d, Nat.div_eq_of_lt (hD ▸ y.val.b_lt_d),
        zero_add, zero_add] at hK
      exact hK
    have hb : x.val.b = y.val.b := by
      have hh := congrArg (· % x.val.d) hK
      unfold LevelSixDeterminantCuspData.phase at hh
      rw [← hD, Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt x.val.b_lt_d, Nat.mod_eq_of_lt (hD ▸ y.val.b_lt_d)] at hh
      exact hh
    exact Subtype.ext (LevelSixDeterminantCuspData.ext
      (Subtype.ext (Prod.ext (x.property.1.trans y.property.1.symm) hJ)) hA hb hD)
  · rintro ⟨⟨⟨a,d⟩, had⟩, ⟨k,hk⟩⟩
    obtain ⟨hdet, hwd, hg⟩ := (block_mem hn).mp had
    have ha : 0 < a := by
      by_contra! ha
      obtain rfl : a = 0 := by omega
      exact hn.ne' (by simpa using hdet.symm)
    obtain ⟨⟨j,b⟩, hjb⟩ := (finProdFinEquiv : Fin w × Fin d ≃ Fin (w * d)).surjective k
    have hj₆ : j.val < 6 := j.isLt.trans_le (Nat.le_of_dvd (by decide) (levelSixCuspWidth_dvd i))
    let C : LevelSixCuspIndex := ⟨(i, ⟨j.val, hj₆⟩), j.isLt⟩
    let x : LevelSixDeterminantCuspData n := ⟨C, a, b.val, d, ha, b.isLt, hdet, hwd⟩
    have he : x.phase = k.val := (finProdFinEquiv_phase j b).symm.trans
      (congrArg Fin.val hjb)
    have hU : x.representative.traceUnit := (x.traceUnit_iff h6).mpr
      ⟨hg, by
        change Nat.Coprime (x.phase % w) w
        rwa [he]⟩
    refine ⟨⟨x, rfl, hU⟩, ?_⟩
    apply Sigma.ext
    · exact Subtype.ext rfl
    · exact heq_of_eq (Subtype.ext (Fin.ext he))

private noncomputable def unitResidueEquiv (w d : ℕ) :
    UnitPhase w d ≃ Fin d × {t : Fin w // Nat.Coprime t.val w} := by
  let e := (finCongr (Nat.mul_comm w d)).trans
    (finProdFinEquiv : Fin d × Fin w ≃ Fin (d * w)).symm
  have he (k : Fin (w * d)) : (e k).2.val = k.val % w := by
    change ((finProdFinEquiv : Fin d × Fin w ≃ Fin (d * w)).symm
      (finCongr (Nat.mul_comm w d) k)).2.val = _
    rw [finProdFinEquiv_symm_apply]
    rfl
  exact (e.subtypeEquiv (q := fun z : Fin d × Fin w ↦ Nat.Coprime z.2.val w)
    (fun k ↦ by rw [he])).trans
    { toFun := fun z ↦ (z.val.1, ⟨z.val.2, z.property⟩)
      invFun := fun z ↦ ⟨(z.1, z.2.val), z.2.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private theorem card_coprime_fin (w : ℕ) :
    Nat.card {t : Fin w // Nat.Coprime t.val w} = Nat.totient w := by
  rw [Nat.totient_eq_card_lt_and_coprime]
  exact Nat.card_congr {
    toFun := fun t ↦ ⟨t.val.val, t.val.isLt, t.property.symm⟩
    invFun := fun t ↦ ⟨⟨t.val, t.property.1⟩, t.property.2.symm⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl }

private theorem card_unitPhase (w d : ℕ) :
    Fintype.card (UnitPhase w d) = Nat.totient w * d := by
  rw [← Nat.card_eq_fintype_card, Nat.card_congr (unitResidueEquiv w d), Nat.card_prod,
    Nat.card_fin, card_coprime_fin, mul_comm]

/-- The phase count is the cardinality of the actual trace-unit cusp fiber. -/
theorem card_levelSixUnitCuspFiber {n : ℕ} (hn : 0 < n) (h6 : 6 ∣ n) (i : Fin 4) :
    Nat.card (LevelSixUnitCuspFiber n i) = levelSixUnitPhaseCount n (levelSixCuspWidth i) := by
  classical
  rw [Nat.card_congr (unitCuspPhaseEquiv hn h6 i), Nat.card_eq_fintype_card,
    Fintype.card_sigma, levelSixUnitPhaseCount, Finset.mul_sum]
  rw [Finset.sum_subtype (levelSixUnitBlockPairs n (levelSixCuspWidth i)) (fun _ ↦ Iff.rfl)
    (fun ad ↦ Nat.totient (levelSixCuspWidth i) * ad.2)]
  apply Finset.sum_congr rfl
  intro ad _
  exact card_unitPhase _ _

end NewmanParity
