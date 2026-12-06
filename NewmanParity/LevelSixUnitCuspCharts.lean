module

public import NewmanParity.LevelSixUnitDiagonal
public import NewmanParity.LevelSixUnitCuspPhases
public import NewmanParity.LevelSixCuspBlockExpansion
import all NewmanParity.LevelSixDiagonalCuspBlocks
import all NewmanParity.LevelSixCuspRepresentatives
import all NewmanParity.LevelSixHauptmodulCusps
import all NewmanParity.LevelSixWeightFourCuspTransport
import all NewmanParity.EtaCusps

/-!
# The actual ordinary cusp charts of the determinant product

The relevant rational affine point is the same one as for the extended
coordinate, but its Atkin–Lehner chart cannot be omitted. Keeping that
chart distinguishes the unique pole from the three finite cusp values.
-/

public section

open Complex Filter Function.Periodic Matrix Topology UpperHalfPlane ModularGroup
open scoped MatrixGroups

namespace NewmanParity

/-- The transformation from the pole cusp to one of the four actual charts. -/
@[expose] noncomputable def levelSixOrdinaryCuspChart (i : Fin 4) : ℍ → ℍ :=
  ![id, levelSixFricke, levelSixAtkinLehnerTwo, levelSixAtkinLehnerThree] i

/-- The value of the ordinary coordinate at a finite cusp; the entry at
index zero is unused, since the pole is at that cusp. -/
@[expose] noncomputable def levelSixOrdinaryCuspConstant (i : Fin 4) : ℂ :=
  ![0, 11 / 2, -5 / 2, -7 / 2] i

/-- Nonzero first coefficient at a finite cusp in its own width-one chart. -/
@[expose] noncomputable def levelSixOrdinaryCuspSlope (i : Fin 4) : ℂ :=
  ![0, 72, -8, 9] i

theorem levelSixOrdinaryCuspSlope_ne_zero {i : Fin 4} (hi : i ≠ 0) :
    levelSixOrdinaryCuspSlope i ≠ 0 := by
  fin_cases i <;> norm_num [levelSixOrdinaryCuspSlope] at *

/-- The normalized difference from each genuine finite cusp value has a
finite, nonzero limit in that cusp's parameter. -/
theorem tendsto_levelSixOrdinaryCuspChart_sub_const_div (i : Fin 4) (hi : i ≠ 0) :
    Tendsto (fun z : ℍ ↦ (levelSixOrdinaryX (levelSixOrdinaryCuspChart i z) -
      levelSixOrdinaryCuspConstant i) / qParam 1 (z : ℂ))
      atImInfty (𝓝 (levelSixOrdinaryCuspSlope i)) := by
  have h (j : Fin 3) :=
    (analyticAt_levelSixOrdinaryFiniteCuspFactor j).1.continuousAt.tendsto.comp
      (qParam_tendsto_atImInfty zero_lt_one)
  fin_cases i
  · exact (hi rfl).elim
  · have hh := h 2
    rw [(analyticAt_levelSixOrdinaryFiniteCuspFactor 2).2] at hh
    apply hh.congr'
    filter_upwards with z
    change levelSixOrdinaryFiniteCuspFactor 2 (qParam 1 (z : ℂ)) =
      (levelSixOrdinaryX (levelSixFricke z) - levelSixOrdinaryFiniteCuspValue 2) / _
    rw [(levelSixOrdinaryX_finiteCuspCharts z).2.2, add_sub_cancel_left,
      mul_div_cancel_left₀ _ (qParam_ne_zero _)]
  · have hh := h 0
    rw [(analyticAt_levelSixOrdinaryFiniteCuspFactor 0).2] at hh
    apply hh.congr'
    filter_upwards with z
    change levelSixOrdinaryFiniteCuspFactor 0 (qParam 1 (z : ℂ)) =
      (levelSixOrdinaryX (levelSixAtkinLehnerTwo z) - levelSixOrdinaryFiniteCuspValue 0) / _
    rw [(levelSixOrdinaryX_finiteCuspCharts z).1, add_sub_cancel_left,
      mul_div_cancel_left₀ _ (qParam_ne_zero _)]
  · have hh := h 1
    rw [(analyticAt_levelSixOrdinaryFiniteCuspFactor 1).2] at hh
    apply hh.congr'
    filter_upwards with z
    change levelSixOrdinaryFiniteCuspFactor 1 (qParam 1 (z : ℂ)) =
      (levelSixOrdinaryX (levelSixAtkinLehnerThree z) - levelSixOrdinaryFiniteCuspValue 1) / _
    rw [(levelSixOrdinaryX_finiteCuspCharts z).2.1, add_sub_cancel_left,
      mul_div_cancel_left₀ _ (qParam_ne_zero _)]

/-- The ordinary coordinate tends to the finite cusp's value. -/
theorem tendsto_levelSixOrdinaryCuspChart (i : Fin 4) (hi : i ≠ 0) :
    Tendsto (fun z : ℍ ↦ levelSixOrdinaryX (levelSixOrdinaryCuspChart i z)) atImInfty
      (𝓝 (levelSixOrdinaryCuspConstant i)) := by
  have h := (tendsto_const_nhds (x := levelSixOrdinaryCuspConstant i)).add
    ((qParam_tendsto_atImInfty zero_lt_one).mul
      (tendsto_levelSixOrdinaryCuspChart_sub_const_div i hi))
  simp only [zero_mul, add_zero] at h
  apply h.congr'
  filter_upwards with z
  rw [mul_div_cancel₀ _ (qParam_ne_zero _), add_sub_cancel]

private theorem cuspRepresentative_eq_ordinaryChart (i : Fin 4) (z : ℍ) :
    cuspRepresentative i • z = levelSixOrdinaryCuspChart i
      (inverseCuspWidth (levelSixCuspWidth i) (levelSixCuspWidth_pos i) • z) := by
  fin_cases i
  · change (1 : SL(2, ℤ)) • z = inverseCuspWidth 1 (by decide) • z
    apply UpperHalfPlane.ext
    simp [inverseCuspWidth, coe_pos_real_smul]
  · change S • z = levelSixFricke (inverseCuspWidth 6 (by decide) • z)
    simp only [cuspS_smul, sixthScale, inverseCuspWidth, one_div, Nat.cast_ofNat]
  · change cuspTwoMatrix • z = levelSixAtkinLehnerTwo (inverseCuspWidth 2 (by decide) • z)
    simp only [cuspTwoMatrix_smul, halfScale, inverseCuspWidth, one_div, Nat.cast_ofNat]
  · change cuspThreeMatrix • z = levelSixAtkinLehnerThree (inverseCuspWidth 3 (by decide) • z)
    simp only [cuspThreeMatrix_smul, thirdScale, inverseCuspWidth, one_div, Nat.cast_ofNat]

/-- The actual integral representative maps to the specified ordinary cusp
chart with effective affine denominator `d*w`. -/
theorem LevelSixDeterminantCuspBlock.representative_smul_eq_ordinaryChart {n : ℕ}
    (hn : 0 < n) (B : LevelSixDeterminantCuspBlock n) (k : Fin B.den) (z : ℍ) :
    ((levelSixDeterminantCuspBlockEquiv n).symm ⟨B,k⟩).representative.realMatrix hn • z =
      levelSixOrdinaryCuspChart B.i (B.point k z) := by
  let x := B.toCuspData k
  let U := triangularReal x.a x.b x.d x.a_pos (Nat.zero_lt_of_lt x.b_lt_d)
  let j : ℤ := ((k.val / B.d : ℕ) : ℤ)
  change x.representative.realMatrix hn • z = _
  rw [x.representative_realMatrix_smul hn]
  change (cuspRepresentative B.i * T ^ j) • (U • z) = _
  rw [mul_smul, cuspRepresentative_eq_ordinaryChart]
  congr 1
  apply UpperHalfPlane.ext
  rw [coe_pos_real_smul, modular_T_zpow_smul, coe_vadd, B.point_coe]
  simp only [inverseCuspWidth, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast,
    Complex.ofReal_intCast]
  rw [show ((U • z : ℍ) : ℂ) = ((x.a : ℂ) * z + (x.b : ℂ)) / x.d from
    triangularReal_smul_coe _ _ _ _ _ _]
  dsimp only [j]
  rw [Int.cast_natCast]
  have hden : (B.den : ℂ) = (B.d : ℂ) * (levelSixCuspWidth B.i : ℂ) := by
    rw [LevelSixDeterminantCuspBlock.den, Nat.cast_mul]
  have hb : (B.d : ℂ) ≠ 0 := by exact_mod_cast B.d_pos.ne'
  have hw : (levelSixCuspWidth B.i : ℂ) ≠ 0 := by
    exact_mod_cast (levelSixCuspWidth_pos B.i).ne'
  change (↑(levelSixCuspWidth B.i) : ℂ)⁻¹ *
      ((↑(k.val / B.d) : ℂ) + (((B.a : ℂ) * z + ↑(k.val % B.d)) / ↑B.d)) = _
  rw [hden, ← show (↑(k.val % B.d + B.d * (k.val / B.d)) : ℂ) = (k.val : ℂ) by
    rw [Nat.mod_add_div]]
  push_cast
  field_simp [hb, hw]
  ring

/-- Admissible blocks are determined by their genuine ordinary cusp and
absence of simultaneously divisible factors at primes outside its width. -/
abbrev LevelSixUnitCuspBlock (n : ℕ) :=
  {B : LevelSixDeterminantCuspBlock n // Nat.gcd (Nat.gcd B.a B.d) 6 ∣ levelSixCuspWidth B.i}

/-- The admissible phases are precisely the units modulo their ordinary width. -/
abbrev LevelSixUnitBlockPhase {n : ℕ} (B : LevelSixUnitCuspBlock n) :=
  {k : Fin B.val.den // Nat.Coprime (k.val % levelSixCuspWidth B.val.i) (levelSixCuspWidth B.val.i)}

private theorem phase_toCuspData {n : ℕ} (B : LevelSixDeterminantCuspBlock n) (k : Fin B.den) :
    (B.toCuspData k).phase = k.val := by
  change k.val % B.d + (k.val / B.d) * B.d = _
  rw [Nat.mul_comm (k.val / B.d), Nat.mod_add_div]

private theorem traceUnit_toCuspData_iff {n : ℕ} (h6 : 6 ∣ n)
    (B : LevelSixDeterminantCuspBlock n) (k : Fin B.den) :
    (B.toCuspData k).representative.traceUnit ↔
      (Nat.gcd (Nat.gcd B.a B.d) 6 ∣ levelSixCuspWidth B.i) ∧
        Nat.Coprime (k.val % levelSixCuspWidth B.i) (levelSixCuspWidth B.i) := by
  rw [(B.toCuspData k).traceUnit_iff h6, phase_toCuspData]
  rfl

/-- Exact reindexing by all admissible blocks and all allowed phases. -/
noncomputable def levelSixUnitCuspBlockEquiv {n : ℕ} (hn : 0 < n) (h6 : 6 ∣ n) :
    (Σ B : LevelSixUnitCuspBlock n, LevelSixUnitBlockPhase B) ≃ LevelSixUnitDeterminantCoset n := by
  let f : (Σ B : LevelSixUnitCuspBlock n, LevelSixUnitBlockPhase B) ≃
      {X : Σ B : LevelSixDeterminantCuspBlock n, Fin B.den //
        (Nat.gcd (Nat.gcd X.1.a X.1.d) 6 ∣ levelSixCuspWidth X.1.i) ∧
          Nat.Coprime (X.2.val % levelSixCuspWidth X.1.i) (levelSixCuspWidth X.1.i)} :=
    { toFun := fun ⟨⟨B,hB⟩,⟨k,hk⟩⟩ ↦ ⟨⟨B,k⟩,hB,hk⟩
      invFun := fun ⟨⟨B,k⟩,hB,hk⟩ ↦ ⟨⟨B,hB⟩,⟨k,hk⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact f.trans (((levelSixDeterminantCuspBlockEquiv n).symm.subtypeEquiv
    (q := fun x ↦ x.representative.traceUnit)
    (fun ⟨B,k⟩ ↦ (traceUnit_toCuspData_iff h6 B k).symm)).trans
    ((levelSixDeterminantCuspDataEquiv hn).subtypeEquiv (fun x ↦ by
      rw [levelSixDeterminantCuspDataEquiv_apply, LevelSixDeterminantCuspData.coset,
        levelSixDeterminantCosetTraceUnit_mk])))

/-- After reindexing by the exact ordinary block, the point in the actual
factor is its affine point in the specified cusp's Atkin chart. -/
theorem levelSixUnitDeterminantValue_eq_cuspBlock {n : ℕ} (hn : 0 < n) (h6 : 6 ∣ n)
    (B : LevelSixUnitCuspBlock n) (k : LevelSixUnitBlockPhase B) (z : ℍ) :
    levelSixUnitDeterminantValue hn (levelSixUnitCuspBlockEquiv hn h6 ⟨B,k⟩) z =
      levelSixOrdinaryX (levelSixOrdinaryCuspChart B.val.i (B.val.point k.val z)) := by
  let x := B.val.toCuspData k.val
  have hx : x.representative.traceUnit :=
    (traceUnit_toCuspData_iff h6 B.val k.val).mpr ⟨B.property,k.property⟩
  have hx' : levelSixDeterminantCosetTraceUnit (levelSixDeterminantCuspDataEquiv hn x) := by
    rw [levelSixDeterminantCuspDataEquiv_apply, LevelSixDeterminantCuspData.coset,
      levelSixDeterminantCosetTraceUnit_mk]
    exact hx
  change levelSixUnitDeterminantValue hn
    ⟨levelSixDeterminantCuspDataEquiv hn x, hx'⟩ z = _
  have hC : (⟨levelSixDeterminantCuspDataEquiv hn x, hx'⟩ : LevelSixUnitDeterminantCoset n) =
      ⟨Quotient.mk _ x.representative, (levelSixDeterminantCosetTraceUnit_mk _).mpr hx⟩ := by
    exact Subtype.ext (levelSixDeterminantCuspDataEquiv_apply hn x)
  rw [hC, levelSixUnitDeterminantValue_mk hn x.representative hx]
  exact congrArg levelSixOrdinaryX (B.val.representative_smul_eq_ordinaryChart hn k.val z)

end NewmanParity
