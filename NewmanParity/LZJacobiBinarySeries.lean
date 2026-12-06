module

public import NewmanParity.LZJacobiIntegralLedger
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Ring

/-!
# The binary Laurent series in the ordinary cusp variable

For the split (unit-residue) component, extract the elliptic exponent `1`
from the odd-cleared ledger. In characteristic two the quarter difference
is a product of two sparse half-characteristic sums. After multiplying by
one Euler factor, the common remaining reciprocal has exponent `35`.
-/

public section

open PowerSeries

namespace NewmanParity

/-- The triangular degree `m(m+1)/2` in the half theta characteristic. -/
@[expose] def jacobiTriangular : ℕ → ℕ
  | 0 => 0
  | n + 1 => jacobiTriangular n + (n + 1)

private theorem triangular_two (m : ℕ) : 2 * jacobiTriangular m = m * (m + 1) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [jacobiTriangular, Nat.mul_add, ih]; ring

private theorem le_triangular (m : ℕ) : m ≤ jacobiTriangular m := by
  cases m <;> simp [jacobiTriangular]

/-- Expanding a triangular-exponent series by `q=t²` gives the half theta exponents. -/
theorem expand_jacobiTriangular {R : Type*} [CommRing R] (c : ℕ → R) :
    (jacobiSparseSeries jacobiTriangular c).expand 2 (by decide) =
      jacobiSparseSeries (fun m ↦ m*(m+1)) c := by
  ext n
  by_cases hn : 2 ∣ n
  · obtain ⟨k, rfl⟩ := hn
    rw [coeff_expand_mul]
    simp only [jacobiSparseSeries, coeff_mk, ← triangular_two, Nat.mul_right_inj (by decide : 2 ≠ 0)]
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro m _ hm
    apply ite_eq_right
    have hd := le_triangular m
    simp only [Finset.mem_range, not_lt] at hm
    omega
  · rw [coeff_expand_of_not_dvd _ _ _ hn]
    simp only [jacobiSparseSeries, coeff_mk]
    symm
    apply Finset.sum_eq_zero
    intro m _
    exact ite_eq_right (fun h ↦ hn ⟨jacobiTriangular m, h.symm.trans (triangular_two m).symm⟩)

/-- The two sparse ordinary-`q` series of the half characteristic, before
changing any coefficient signs. -/
@[expose] def jacobiHalfQSeries {R : Type*} [Semiring R] (z zi : R) : PowerSeries R :=
  jacobiSparseSeries jacobiTriangular (fun m ↦ z^m + zi^(m+1))

/-- The terms whose elliptic signs change, in the ordinary-`q` variable. -/
@[expose] def jacobiHalfOddQSeries {R : Type*} [Semiring R] (z zi : R) : PowerSeries R :=
  jacobiSparseSeries jacobiTriangular (fun m ↦ if Even m then zi^(m+1) else z^m)

/-- The binary split polynomial after factoring out the reciprocal of the
Euler product. Here `e` and `h` are the ordinary-`q` divisor-sum tails. -/
@[expose] noncomputable def jacobiBinaryCoreQ {R : Type*} [CommRing R] (z zi : R) : PowerSeries R :=
  let H := jacobiHalfQSeries z zi
  let D := jacobiHalfOddQSeries z zi
  let V := D * (H + D)
  let e := PowerSeries.map (Int.castRingHom R) (jacobiEisensteinTailInt 3)
  let h := PowerSeries.map (Int.castRingHom R) jacobiMixedTailInt
  C z ^ 6 * (H^2 * V^5 + H^10 * V * (e^2 + h))

private theorem expand_binaryCoreQ {R : Type*} [CommRing R] (z zi : R) :
    (jacobiBinaryCoreQ z zi).expand 2 (by decide) =
      let H := jacobiHalfSeries z zi
      let D := jacobiHalfOddSeries z zi
      let V := D * (H + D)
      let e := jacobiLiftQSeries R (jacobiEisensteinTailInt 3)
      let h := jacobiLiftQSeries R jacobiMixedTailInt
      C z ^ 6 * (H^2 * V^5 + H^10 * V * (e^2 + h)) := by
  simp only [jacobiBinaryCoreQ, jacobiHalfQSeries, jacobiHalfOddQSeries, map_mul, map_add,
    map_pow, expand_C, expand_jacobiTriangular, jacobiHalfSeries, jacobiHalfOddSeries, jacobiLiftQSeries,
    RingHom.comp_apply]
  rfl

private theorem expand_invOfUnit_one {R : Type*} [CommRing R] (g : PowerSeries R)
    (hg : g.constantCoeff = 1) :
    (g.invOfUnit 1).expand 2 (by decide) = (g.expand 2 (by decide)).invOfUnit 1 := by
  let F := (PowerSeries.expand 2 (by decide) (R := R)).toRingHom
  have hu : IsUnit (F g) := isUnit_iff_constantCoeff.mpr (by simp [F, hg])
  apply hu.mul_right_cancel
  change F (g.invOfUnit 1) * F g = (F g).invOfUnit 1 * F g
  rw [← map_mul, invOfUnit_mul _ 1 (by simpa using hg), map_one,
    invOfUnit_mul _ 1 (by simp [F, hg])]

/-- In characteristic two, the odd-cleared Taylor ledger in `t` is the
binary Laurent polynomial times an eta reciprocal, in `q=t²`. -/
theorem zagierJacobiSixOddClearedTaylor_charTwo {R : Type*} [CommRing R] [CharP R 2] (z zi : R) :
    zagierJacobiSixOddClearedTaylor z zi =
      (jacobiBinaryCoreQ z zi * (etaProduct R).invOfUnit 1 ^ 36).expand 2 (by decide) := by
  let _ : CharP (PowerSeries R) 2 := charP_of_injective_ringHom (f := C)
    (by intro a b h; simpa only [constantCoeff_C] using congrArg constantCoeff h) 2
  have ht : (2 : R) = 0 := CharP.cast_eq_zero R 2
  have hneg (a : R) : -a = a := by linear_combination -a * ht
  rw [zagierJacobiSixOddClearedTaylor, zagierJacobiSixOddClearedIntegral_charTwo,
    jacobiGeneratorQuarterDifference_charTwo, jacobiGeneratorATaylor, hneg, hneg,
    map_mul, map_pow, expand_invOfUnit_one _ (by simp), expand_binaryCoreQ]
  change _ = _
  unfold jacobiEtaInvCube
  ring

/-- The odd-cleared integral ordinary-`q` series of the split Jacobi
component multiplied by the Euler part of eta. -/
@[expose] noncomputable def splitJacobiOddClearedSeries : PowerSeries ℤ :=
  etaProduct ℤ * PowerSeries.mk fun n ↦ zagierJacobiSixOddClearedCoeff n 1

private abbrev BinaryLaurent := AddMonoidAlgebra (ZMod 2) ℤ

local instance : CharP (AddMonoidAlgebra (ZMod 2) ℤ) 2 :=
  charP_of_injective_ringHom (f := algebraMap (ZMod 2) BinaryLaurent) (by
    intro a b h
    have hc := congrArg (fun P : BinaryLaurent ↦ P.coeff 0) h
    change (AddMonoidAlgebra.single (0 : ℤ) a).coeff 0 =
      (AddMonoidAlgebra.single (0 : ℤ) b).coeff 0 at hc
    simpa using hc) 2

/-- Extract one elliptic Laurent exponent coefficient-wise from a binary series. -/
@[expose] noncomputable def binaryLaurentMoment (r : ℤ)
    (P : PowerSeries (AddMonoidAlgebra (ZMod 2) ℤ)) :
    PowerSeries (ZMod 2) :=
  PowerSeries.mk (fun n ↦ (P.coeff n).coeff r)

private theorem binaryLaurentMoment_mul (r : ℤ) (E : PowerSeries (ZMod 2))
    (F : PowerSeries BinaryLaurent) :
    binaryLaurentMoment r (PowerSeries.map (algebraMap (ZMod 2) BinaryLaurent) E * F) =
      E * binaryLaurentMoment r F := by
  ext n
  rw [binaryLaurentMoment, coeff_mk, coeff_mul, coeff_mul]
  let ev : BinaryLaurent →+ ZMod 2 :=
    (Finsupp.lapply (R := ZMod 2) (M := ZMod 2) r).toAddMonoidHom.comp
      AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom
  change ev _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [coeff_map, binaryLaurentMoment, coeff_mk]
  change (AddMonoidAlgebra.single 0 (E.coeff i.1) * F.coeff i.2).coeff r = _
  exact AddMonoidAlgebra.coeff_single_zero_mul _ _ _

/-- The formal binary series to compare against the Euler power. -/
@[expose] noncomputable def splitJacobiBinaryCore : PowerSeries (ZMod 2) :=
  binaryLaurentMoment 1 (jacobiBinaryCoreQ
    (AddMonoidAlgebra.single 1 1 : AddMonoidAlgebra (ZMod 2) ℤ) (AddMonoidAlgebra.single (-1) 1))

/-- Multiplying the binary Euler-compensated split series by `η(q)^35`
(without its fractional monomial) gives the sparse binary core. -/
theorem eta_pow_mul_splitJacobiOddClearedSeries :
    etaProduct (ZMod 2)^35 * PowerSeries.map (Int.castRingHom (ZMod 2)) splitJacobiOddClearedSeries =
      splitJacobiBinaryCore := by
  let E := etaProduct (ZMod 2)
  let A := jacobiBinaryCoreQ (AddMonoidAlgebra.single 1 1 : BinaryLaurent)
    (AddMonoidAlgebra.single (-1) 1)
  let F := algebraMap (ZMod 2) BinaryLaurent
  have hc :
      PowerSeries.map (Int.castRingHom (ZMod 2)) (PowerSeries.mk (fun n ↦
        zagierJacobiSixOddClearedCoeff n 1)) = binaryLaurentMoment 1
          (PowerSeries.map F (E.invOfUnit 1 ^ 36) * A) := by
    ext n
    rw [coeff_map, coeff_mk]
    change (zagierJacobiSixOddClearedCoeff n 1 : ZMod 2) = _
    rw [cast_zagierJacobiSixOddClearedCoeff,
      zagierJacobiSixOddClearedTaylor_charTwo, coeff_expand_mul, binaryLaurentMoment, coeff_mk]
    rw [map_pow, map_invOfUnit_one F _ (by simp [E]), map_etaProduct, mul_comm A]
  rw [splitJacobiOddClearedSeries, map_mul, map_etaProduct, hc, binaryLaurentMoment_mul]
  change E^35 * (E * (E.invOfUnit 1 ^ 36 * binaryLaurentMoment 1 A)) = binaryLaurentMoment 1 A
  have hE : E^36 * E.invOfUnit 1 ^ 36 = 1 := by
    rw [← mul_pow, mul_invOfUnit _ 1 (by simp [E]), one_pow]
  rw [← mul_assoc, ← pow_succ, ← mul_assoc, hE, one_mul]

end NewmanParity
