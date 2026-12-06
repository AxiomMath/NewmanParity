import NewmanParity.CMEdgeTrace
import NewmanParity.LevelSixBinaryFaber
import NewmanParity.LevelSixFaberTraceProducts

/-!
# The two level primes in the actual binary CM trace

The reduced level-six polynomial is the multiset of actual ordinary eta
values on ideal classes. Its logarithmic-derivative coefficients are the
corresponding Faber sums. Doubling squares a binary trace; tripling adds a
pair of classical Faber sums that cancel by translation of the actual
class of the prime over three.
-/

namespace NewmanParity

open NumberField Polynomial
open scoped BigOperators LaurentSeries Nat

noncomputable section

private abbrev F := ZMod 2
private abbrev K := AlgebraicClosure ComplexTwoResidue
private abbrev ι : F →+* K := ZMod.castHom (dvd_refl 2) K

private theorem normalizedTraceSeries_linear_prod {R I : Type*} [Field R]
    (U : Finset I) (v : I → R) :
    normalizedTraceSeries (∏ i ∈ U, (X - C (v i))) =
      ∏ i ∈ U, faberFactor (levelSixRegular R) (v i) := by
  classical
  let Q : PowerSeries R →+* LaurentSeries R := HahnSeries.ofPowerSeries ℤ R
  let q := Q PowerSeries.X
  let J := levelSixJ R
  let P := ∏ i ∈ U, (X - C (v i))
  change normalizedTraceSeries P = _
  apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
  rw [coe_normalizedTraceSeries_eq]
  have hn : P.natDegree = U.card := by
    dsimp only [P]
    rw [natDegree_prod _ _ (fun _ _ ↦ (monic_X_sub_C _).ne_zero)]
    simp only [natDegree_X_sub_C, Finset.sum_const, nsmul_eq_mul, mul_one]
    rfl
  have he (x : R) : Q (faberFactor (levelSixRegular R) x) =
      q * (X - C x : R[X]).eval₂ HahnSeries.C J := by
    have hq : q * (HahnSeries.single (-1 : ℤ) 1 : LaurentSeries R) = 1 := by
      rw [show q = HahnSeries.single (1 : ℤ) 1 from HahnSeries.ofPowerSeries_X,
        HahnSeries.single_mul_single]
      simp [HahnSeries.single_zero_one]
    simp only [faberFactor, map_sub, map_mul, Q, HahnSeries.ofPowerSeries_C,
      eval₂_sub, eval₂_X, eval₂_C, mul_sub, J, levelSixJ_eq_single_mul_regular,
      ← mul_assoc, hq, one_mul, q, mul_comm (HahnSeries.C x)]
  change q ^ P.natDegree * (eval₂RingHom HahnSeries.C J) P = Q (∏ i ∈ U, _)
  rw [hn]
  dsimp only [P]
  simp only [map_prod, he, Finset.prod_mul_distrib, Finset.prod_const, coe_eval₂RingHom]

/-- In characteristic zero the normalized integral trace coefficient is the
actual weighted Faber orbit sum. In the split progression every extended
projective stabilizer has order one, so no extra factor arises. -/
theorem coeff_cmTraceSeriesInt_complex_eq_faberWeightedTrace {D : ℕ} (hd : 0 < D)
    (hD : D % 24 = 23) (hsq : Squarefree D) (n : ℕ) :
    (↑((cmTraceSeriesInt hd hD hsq).coeff n) : ℂ) = levelSixFaberWeightedTrace hd n := by
  classical
  let : Finite (LevelSixCMOrbit hd) := finite_levelSixCMOrbit hd
  let : Fintype (LevelSixCMOrbit hd) := Fintype.ofFinite _
  let v := levelSixCMOrbitJ hd
  let P := cmLevelSixClassPolynomialInt hd hD hsq
  let f := Int.castRingHom ℂ
  have hPm : P.Monic := monic_cmLevelSixClassPolynomialInt hd hD hsq
  have hP : P.map f = ∏ Q : LevelSixCMOrbit hd, (X - C (v Q)) := by
    rw [map_cmLevelSixClassPolynomialInt, cmLevelSixClassPolynomial]
  have hnum : Fintype.card (LevelSixCMOrbit hd) = cmClassNumber D := by
    rw [← cmLevelSixClassPolynomial_natDegree hd hD hsq, cmLevelSixClassPolynomial,
      Polynomial.natDegree_prod _ _ (fun _ _ ↦ (monic_X_sub_C _).ne_zero)]
    simp
  have hseries : PowerSeries.map f (cmTraceSeriesInt hd hD hsq) =
      ∑ Q : LevelSixCMOrbit hd, faberSeries (levelSixRegular ℂ) (v Q) := by
    rw [cmTraceSeriesInt, map_sub, map_natCast,
      map_regularLogDerivative f _ (constantCoeff_normalizedTraceSeries hPm),
      map_normalizedTraceSeries f hPm, hP, normalizedTraceSeries_linear_prod,
      sum_faberSeries _ _ _ (constantCoeff_levelSixRegular ℂ), Finset.card_univ, hnum]
  change f ((cmTraceSeriesInt hd hD hsq).coeff n) = _
  rw [← PowerSeries.coeff_map, hseries,
    levelSixFaberWeightedTrace_eq_sum_of_split hd (by simpa [Nat.ModEq] using hD), map_sum]
  exact Finset.sum_congr rfl fun Q _ ↦
    coeff_faberSeries _ (constantCoeff_levelSixRegular ℂ) _ n

/-- The actual integral trace coefficients reduce to the Faber sums on the
actual horizontal CM residues, with one value per ideal class. -/
theorem coeff_cmTraceSeriesInt_modTwo_eq_orbitSum {D : ℕ} (hd : 0 < D)
    (hD : D % 24 = 23) (hsq : Squarefree D) (n : ℕ) :
    ZMod.castHom (dvd_refl 2) (AlgebraicClosure ComplexTwoResidue)
      ((PowerSeries.map (Int.castRingHom (ZMod 2)) (cmTraceSeriesInt hd hD hsq)).coeff n) =
      ∑ A : ClassGroup (𝓞 (CMField D)),
        (levelSixFaber (ZMod 2) n).eval₂
          (ZMod.castHom (dvd_refl 2) (AlgebraicClosure ComplexTwoResidue))
          (cmHorizontalResidue hd hD hsq A + (cmHorizontalResidue hd hD hsq A)⁻¹) := by
  classical
  let Cl := ClassGroup (𝓞 (CMField D))
  let v (A : Cl) := cmHorizontalResidue hd hD hsq A + (cmHorizontalResidue hd hD hsq A)⁻¹
  let P := cmLevelSixClassPolynomialInt hd hD hsq
  let f := Int.castRingHom K
  have hPm : P.Monic := monic_cmLevelSixClassPolynomialInt hd hD hsq
  have hP : P.map f = ∏ A : Cl, (X - C (v A)) :=
    (cmReducedEtaClassPolynomial_eq_map_levelSixClassPolynomialInt hd hD hsq 1
      levelSixOrientation_one complexTwoAlgClosedResidueMap).symm
  have hseries : PowerSeries.map f (cmTraceSeriesInt hd hD hsq) =
      ∑ A : Cl, faberSeries (levelSixRegular K) (v A) := by
    rw [cmTraceSeriesInt, map_sub, map_natCast,
      map_regularLogDerivative f _ (constantCoeff_normalizedTraceSeries hPm),
      map_normalizedTraceSeries f hPm, hP, normalizedTraceSeries_linear_prod,
      sum_faberSeries _ _ _ (constantCoeff_levelSixRegular K)]
    simp [cmClassNumber, Cl, NumberField.classNumber]
  change ι ((_ : PowerSeries F).coeff n) = ∑ A : Cl, (levelSixFaber F n).eval₂ ι (v A)
  rw [PowerSeries.coeff_map, ← RingHom.comp_apply,
    RingHom.ext_int (ι.comp (Int.castRingHom F)) f,
    ← PowerSeries.coeff_map, hseries, map_sum]
  apply Finset.sum_congr rfl
  intro A _
  simpa only [map_levelSixRegular, levelSixFaber] using
    coeff_faberSeries_eval₂ ι (levelSixRegular F) (constantCoeff_levelSixRegular F) (v A) n

/-- Doubling the index preserves the actual CM trace coefficient modulo two. -/
theorem coeff_cmTraceSeriesInt_modTwo_double {D : ℕ} (hd : 0 < D)
    (hD : D % 24 = 23) (hsq : Squarefree D) (n : ℕ) :
    let S := PowerSeries.map (Int.castRingHom (ZMod 2)) (cmTraceSeriesInt hd hD hsq)
    S.coeff (2 * n) = S.coeff n := by
  dsimp only
  apply ι.injective
  rw [coeff_cmTraceSeriesInt_modTwo_eq_orbitSum, coeff_cmTraceSeriesInt_modTwo_eq_orbitSum]
  simp_rw [levelSixFaber_double_modTwo, eval₂_pow, ← frobenius_def (R := K) 2]
  rw [← map_sum, ← coeff_cmTraceSeriesInt_modTwo_eq_orbitSum, frobenius_def, ← map_pow]
  congr 1
  exact (by decide : ∀ a : ZMod 2, a ^ 2 = a) _

/-- Multiplication by three preserves the actual CM trace coefficient modulo
two, by relabeling the two classical degeneracy images by ideal class. -/
theorem coeff_cmTraceSeriesInt_modTwo_triple {D : ℕ} (hd : 0 < D)
    (hD : D % 24 = 23) (hsq : Squarefree D) (n : ℕ) :
    let S := PowerSeries.map (Int.castRingHom (ZMod 2)) (cmTraceSeriesInt hd hD hsq)
    S.coeff (3 * n) = S.coeff n := by
  classical
  dsimp only
  apply ι.injective
  apply CharTwo.add_eq_zero.mp
  rw [coeff_cmTraceSeriesInt_modTwo_eq_orbitSum, coeff_cmTraceSeriesInt_modTwo_eq_orbitSum,
    ← Finset.sum_add_distrib]
  let Cl := ClassGroup (𝓞 (CMField D))
  let p : Cl := ClassGroup.mk (CMField D) (cmOrientedFractionalIdeal D hD hsq 3 (by decide) 1)
  let f (A : Cl) := (levelOneBinaryFaber n).eval₂ ι
    (algebraMap ComplexTwoResidue K (cmClassJResidue hD hsq A))
  have ht (A : Cl) := cmHorizontalResidue_source_target hd hD hsq A
  simp_rw [eval₂_levelSixFaber_triple_add_modTwo ι (ht _).1, (ht _).2.1, (ht _).2.2]
  change (∑ A : Cl, (f A + f (A / p))) = 0
  have hsum : (∑ A : Cl, f (A / p)) = ∑ A : Cl, f A :=
    Fintype.sum_equiv (Equiv.divRight p) _ _ (fun _ ↦ rfl)
  rw [Finset.sum_add_distrib, hsum, CharTwo.add_self_eq_zero]

private theorem coeff_cmTraceSeriesInt_modTwo_levelPower_mul {D : ℕ} (hd : 0 < D)
    (hD : D % 24 = 23) (hsq : Squarefree D) {p : ℕ} (hp : p = 2 ∨ p = 3)
    (n a : ℕ) :
    let S := PowerSeries.map (Int.castRingHom (ZMod 2)) (cmTraceSeriesInt hd hD hsq)
    S.coeff (p ^ a * n) = S.coeff n := by
  dsimp only
  induction a with
  | zero => rw [pow_zero, one_mul]
  | succ a ih =>
    rw [pow_succ', mul_assoc]
    rcases hp with rfl | rfl
    · exact (coeff_cmTraceSeriesInt_modTwo_double hd hD hsq _).trans ih
    · exact (coeff_cmTraceSeriesInt_modTwo_triple hd hD hsq _).trans ih

/-- Removing all factors of two and three from the index preserves the
coefficient of the actual integral trace modulo two. -/
theorem coeff_cmTraceSeriesInt_modTwo_sixFree {D : ℕ} (hd : 0 < D)
    (hD : D % 24 = 23) (hsq : Squarefree D) (n : ℕ) :
    let S := PowerSeries.map (Int.castRingHom (ZMod 2)) (cmTraceSeriesInt hd hD hsq)
    S.coeff n = S.coeff (sixFree n) := by
  let S := PowerSeries.map (Int.castRingHom (ZMod 2)) (cmTraceSeriesInt hd hD hsq)
  have h (p : ℕ) (hp : p = 2 ∨ p = 3) (m : ℕ) : S.coeff m = S.coeff (ordCompl[p] m) := by
    conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self m p]
    exact coeff_cmTraceSeriesInt_modTwo_levelPower_mul hd hD hsq hp _ _
  exact (h 2 (Or.inl rfl) n).trans (h 3 (Or.inr rfl) (ordCompl[2] n))

end

end NewmanParity
