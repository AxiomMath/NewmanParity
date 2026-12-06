import NewmanParity.LevelThreeAnalyticOrbitSum
import NewmanParity.LevelThreeTateOrbitSum
import NewmanParity.LevelThreeJCusp
import Theorems.Thm_WeierstrassCurve_exists_mem_rationalHomSet_apply_eq_equivOfVariableChangeEq
import Theorems.Thm_PeriodPair_jLattice_ofTau
import Mathlib.Tactic.LinearCombination

/-!
# The complex analytic quotient for the same level-three mark

The marked orbit-sum formulas survive the same Weierstrass change of variables.
They identify the analytic target curve, not just its kernel, with the explicit
Tate quotient equation.
-/

open UpperHalfPlane WeierstrassCurve Complex IsLocalRing
open scoped PeriodPair

namespace NewmanParity

/-- The point specified by `1/3` is an actual point of exact order three. -/
theorem addOrderOf_cmUniformization_one_third (z : ℍ) :
    addOrderOf (cmUniformization (PeriodPair.ofTau z) ((1 : ℂ) / 3)) = 3 := by
  let L := PeriodPair.ofTau z
  let p : ℂ := 1 / 3
  have hp₁ : (3 : ℕ) • p = 1 := by norm_num [p, nsmul_eq_mul]
  have h₁ : (1 : ℂ) ∈ L.lattice := by
    rw [show L.lattice = cmPeriodSpan z from periodPair_ofTau_lattice z, mem_cmPeriodSpan]
    exact ⟨0, 1, by simp⟩
  have h₃ : (3 : ℕ) • cmUniformization L p = 0 := by
    rw [← map_nsmul, hp₁, cmUniformization_eq_zero_iff]
    exact h₁
  exact ((Nat.dvd_prime Nat.prime_three).mp (addOrderOf_dvd_of_nsmul_eq_zero h₃)).resolve_left
    (fun h ↦ one_third_notMem_source_lattice z ((cmUniformization_eq_zero_iff L p).mp
      (AddMonoid.addOrderOf_eq_one_iff.mp h)))

/-- Transport the actual affine point group along a Weierstrass variable change. -/
noncomputable def levelThreeChangePointAddEquiv {K : Type*} [Field K] [DecidableEq K]
    (C : VariableChange K) {W V : WeierstrassCurve K} (h : C • W = V) :
    W.toAffine.Point ≃+ V.toAffine.Point :=
  let E := Affine.Point.equivOfVariableChangeEq h
  { toEquiv := E.symm
    map_add' := by
      obtain ⟨f, _, _, _, hf, _, _⟩ :=
        exists_mem_rationalHomSet_apply_eq_equivOfVariableChangeEq W C h
      intro x y
      apply E.injective
      change E (E.symm (x + y)) = E (E.symm x + E.symm y)
      have hf' (q : V.toAffine.Point) : f q = E q := hf q
      have hfx : f (E.symm x) = x := (hf' _).trans (E.apply_symm_apply _)
      have hfy : f (E.symm y) = y := (hf' _).trans (E.apply_symm_apply _)
      have hr : f (E.symm x + E.symm y) = x + y :=
        (f.map_add _ _).trans (congrArg₂ (fun (a b : W.toAffine.Point) ↦ a + b) hfx hfy)
      exact (E.apply_symm_apply _).trans (hr.symm.trans (hf' _)) }

/-- The coordinate change and its inverse are both rational point maps. -/
theorem levelThreeChangePointAddEquiv_rational {K : Type*} [Field K] [DecidableEq K]
    (C : VariableChange K) {W V : WeierstrassCurve K} (h : C • W = V) :
    (levelThreeChangePointAddEquiv C h).toAddMonoidHom ∈ rationalHomSet K W V ∧
      (levelThreeChangePointAddEquiv C h).symm.toAddMonoidHom ∈ rationalHomSet K V W := by
  obtain ⟨f, hf, g, hg, hF, hgf, hfg⟩ :=
    exists_mem_rationalHomSet_apply_eq_equivOfVariableChangeEq W C h
  let E := levelThreeChangePointAddEquiv C h
  have hf' : E.symm.toAddMonoidHom = f := by ext q; exact (hF q).symm
  have hg' : E.toAddMonoidHom = g := by
    ext q
    apply E.symm.injective
    change E.symm (E q) = E.symm (g q)
    have hQ : f (g q) = q := DFunLike.congr_fun hfg q
    exact (E.symm_apply_apply q).trans (hQ.symm.trans (hF (g q)))
  exact ⟨hg' ▸ hg, hf' ▸ hf⟩

private theorem levelThreeChangePointAddEquiv_coords {K : Type*} [Field K] [DecidableEq K]
    (C : VariableChange K) {W V : WeierstrassCurve K} (h : C • W = V)
    {x y : K} (hn : W.toAffine.Nonsingular x y) :
    levelThreeAffineCoords (levelThreeChangePointAddEquiv C h (.some x y hn)) =
      (Affine.vcXInv C x, Affine.vcYInv C x y) := by
  subst V
  rfl

private theorem cmUniformization_coords (L : PeriodPair) {w : ℂ} (hw : w ∉ L.lattice) :
    levelThreeAffineCoords (cmUniformization L w) = (℘[L] w, ℘'[L] w / 2) := by
  change levelThreeAffineCoords (L.toPoint L.discriminant_ne_zero w) = _
  rw [L.toPoint_of_notMem L.discriminant_ne_zero hw]
  rfl

open scoped Classical in
private theorem changeUniformization_coords (L : PeriodPair) (C : VariableChange ℂ)
    {V : WeierstrassCurve ℂ} (h : C • L.weierstrassCurve = V) {w : ℂ}
    (hw : w ∉ L.lattice) :
    levelThreeAffineCoords (levelThreeChangePointAddEquiv C h (cmUniformization L w)) =
      (Affine.vcXInv C (℘[L] w), Affine.vcYInv C (℘[L] w) (℘'[L] w / 2)) := by
  change levelThreeAffineCoords
    (levelThreeChangePointAddEquiv C h (L.toPoint L.discriminant_ne_zero w)) = _
  rw [L.toPoint_of_notMem L.discriminant_ne_zero hw, levelThreeChangePointAddEquiv_coords]

private theorem inverseChange_orbitSum (C : VariableChange ℂ) (p q s u v : ℂ × ℂ) :
    let f : ℂ × ℂ → ℂ × ℂ := fun xy ↦ (Affine.vcXInv C xy.1, Affine.vcYInv C xy.1 xy.2)
    f p + f q + f s - (f u + f v) = f (p + q + s - (u + v)) := by
  apply Prod.ext <;> simp only [Affine.vcXInv, Affine.vcYInv, Prod.fst_add, Prod.snd_add,
    Prod.fst_sub, Prod.snd_sub] <;> ring

private theorem cmUniformization_marked_orbitSum (z : ℍ) {w : ℂ}
    (hw : w ∉ (levelThreeQuotientPeriod z).lattice) :
    let L := PeriodPair.ofTau z
    let M := levelThreeQuotientPeriod z
    let p := (1 : ℂ) / 3
    let xy (U : PeriodPair) (v : ℂ) : ℂ × ℂ := (℘[U] v, ℘'[U] v / 2)
    xy L w + xy L (w + p) + xy L (w - p) - (xy L p + xy L (-p)) = xy M w := by
  obtain ⟨hx, hy⟩ := levelThreeQuotientPeriod_orbit_formula z hw
  dsimp only at hx hy ⊢
  apply Prod.ext
  · exact hx.symm
  · simp only [Prod.snd_add, Prod.snd_sub, PeriodPair.derivWeierstrassP_neg]
    linear_combination -hy / 2

private theorem exists_eq_some_of_coords {F : Type*} [Field F]
    {W : WeierstrassCurve F} {P : W.toAffine.Point} (hn : P ≠ 0) {x y : F}
    (h : levelThreeAffineCoords P = (x, y)) :
    ∃ h : W.toAffine.Nonsingular x y, P = .some x y h := by
  cases P with
  | zero => exact (hn rfl).elim
  | some xp yp hp =>
    change (xp, yp) = (x, y) at h
    cases h
    exact ⟨hp, rfl⟩

private theorem levelThreeSource_eq_mark_or_neg_of_x_eq_zero {b y : ℂ}
    (h : (levelThreeIntegralTateSource b).toAffine.Nonsingular 0 y) :
    y = 0 ∨ y = -b := by
  have hE := (Affine.equation_iff _ _).mp h.1
  simp only [levelThreeIntegralTateSource, toAffine, mul_zero, zero_mul,
    zero_pow (by decide : 3 ≠ 0), zero_pow (by decide : 2 ≠ 0), add_zero] at hE
  have hh : y * (y + b) = 0 := by linear_combination hE
  exact (mul_eq_zero.mp hh).imp id (fun hy ↦ eq_neg_of_add_eq_zero_left hy)

open scoped Classical in
/-- The explicit rational coordinates of the actual analytic quotient after
normalizing the very same marked source over the complex field. -/
theorem levelThree_changedAnalyticTarget_coordinates (z : ℍ) (C : VariableChange ℂ) {b : ℂ}
    (hSource : C • (PeriodPair.ofTau z).weierstrassCurve = levelThreeIntegralTateSource b)
    (hr : C.r = ℘[PeriodPair.ofTau z] ((1 : ℂ) / 3))
    (ht : C.t = ℘'[PeriodPair.ofTau z] ((1 : ℂ) / 3) / 2) {w : ℂ}
    (hw : w ∉ (levelThreeQuotientPeriod z).lattice) :
    let L := PeriodPair.ofTau z
    let M := levelThreeQuotientPeriod z
    let x := Affine.vcXInv C (℘[L] w)
    let y := Affine.vcYInv C (℘[L] w) (℘'[L] w / 2)
    x ≠ 0 ∧ (levelThreeIntegralTateSource b).toAffine.Equation x y ∧
      (Affine.vcXInv C (℘[M] w), Affine.vcYInv C (℘[M] w) (℘'[M] w / 2)) =
        (levelThreeTateQuotientX b x, levelThreeIntegralTateQuotientY b x y) := by
  let L := PeriodPair.ofTau z
  let M := levelThreeQuotientPeriod z
  let p : ℂ := 1 / 3
  let W := levelThreeIntegralTateSource b
  let e := levelThreeChangePointAddEquiv C hSource
  let U := cmUniformization L
  let P := e (U p)
  let Q := e (U w)
  have hLM := source_lattice_le_levelThreeQuotient z
  have hpL : p ∉ L.lattice := one_third_notMem_source_lattice z
  have hnpL : -p ∉ L.lattice := fun h ↦ hpL (neg_neg p ▸ L.lattice.neg_mem h)
  have hpM : p ∈ M.lattice := (mem_levelThreeQuotientPeriod_lattice z _).mpr ⟨0, 1, by simp [p]⟩
  have hwL : w ∉ L.lattice := fun h ↦ hw (hLM h)
  have hwpp : w + p ∉ L.lattice := fun h ↦
    hw (add_sub_cancel_right w p ▸ M.lattice.sub_mem (hLM h) hpM)
  have hwmp : w - p ∉ L.lattice := fun h ↦
    hw (sub_add_cancel w p ▸ M.lattice.add_mem (hLM h) hpM)
  have hnP : P ≠ 0 := fun h ↦ hpL ((cmUniformization_eq_zero_iff L p).mp (by simpa [P] using h))
  have hnQ : Q ≠ 0 := fun h ↦ hwL ((cmUniformization_eq_zero_iff L w).mp (by simpa [Q] using h))
  have hPcoords : levelThreeAffineCoords P = (0, 0) := by
    change levelThreeAffineCoords (e (U p)) = _
    rw [changeUniformization_coords L C hSource hpL]
    simp only [Affine.vcXInv, Affine.vcYInv, hr, ht, show PeriodPair.ofTau z = L from rfl,
      show (1 : ℂ) / 3 = p from rfl, sub_self, mul_zero]
  obtain ⟨h₀, hP⟩ := exists_eq_some_of_coords hnP hPcoords
  obtain ⟨x, y, hQns, hQ⟩ :
      ∃ (x y : ℂ) (hQns : W.toAffine.Nonsingular x y), Q = .some x y hQns := by
    cases h : Q with
    | zero => exact (hnQ h).elim
    | some x y hns => exact ⟨x, y, hns, rfl⟩
  have hx : x ≠ 0 := by
    intro hx
    subst x
    obtain hy | hy := levelThreeSource_eq_mark_or_neg_of_x_eq_zero hQns
    · subst y
      have hh : Q = P := hQ.trans hP.symm
      have hzero : U (w - p) = 0 := by
        rw [map_sub, sub_eq_zero]
        exact e.injective hh
      exact hwmp ((cmUniformization_eq_zero_iff L _).mp hzero)
    · subst y
      have hh : Q = -P := by
        rw [hP, Affine.Point.neg_some]
        simpa [Affine.negY, levelThreeIntegralTateSource, toAffine] using hQ
      have hzero : U (w + p) = 0 := by
        rw [map_add, add_eq_zero_iff_eq_neg]
        apply e.injective
        simpa [Q, P] using hh
      exact hwpp ((cmUniformization_eq_zero_iff L _).mp hzero)
  let q := levelThreeAffineCoords Q + levelThreeAffineCoords (Q + P) +
      levelThreeAffineCoords (Q - P) - (levelThreeAffineCoords P + levelThreeAffineCoords (-P))
  have hEq : q = (levelThreeTateQuotientX b x, levelThreeIntegralTateQuotientY b x y) := by
    dsimp only [q]
    rw [hP, hQ]
    exact levelThreeIntegralTateOrbitSum_eq hx hQns h₀
  have hQPP : Q + P = e (U (w + p)) := by dsimp only [Q, P]; rw [map_add, map_add]
  have hQMP : Q - P = e (U (w - p)) := by dsimp only [Q, P]; rw [map_sub, map_sub]
  have hNP : -P = e (U (-p)) := by dsimp only [P]; rw [map_neg, map_neg]
  have hq : q = (Affine.vcXInv C (℘[M] w), Affine.vcYInv C (℘[M] w) (℘'[M] w / 2)) := by
    dsimp only [q]
    rw [hQPP, hQMP, hNP]
    dsimp only [Q, P, U, e]
    rw [changeUniformization_coords L C hSource hwL,
      changeUniformization_coords L C hSource hwpp, changeUniformization_coords L C hSource hwmp,
      changeUniformization_coords L C hSource hpL, changeUniformization_coords L C hSource hnpL]
    let xy (v : ℂ) : ℂ × ℂ := (℘[L] v, ℘'[L] v / 2)
    rw [inverseChange_orbitSum C (xy w) (xy (w + p)) (xy (w - p)) (xy p) (xy (-p)),
      cmUniformization_marked_orbitSum z hw]
  have hXY : (x, y) = (Affine.vcXInv C (℘[L] w), Affine.vcYInv C (℘[L] w) (℘'[L] w / 2)) :=
    (congrArg levelThreeAffineCoords hQ).symm.trans (changeUniformization_coords L C hSource hwL)
  dsimp only
  have hX := congrArg Prod.fst hXY
  have hY := congrArg Prod.snd hXY
  dsimp only at hX hY
  rw [← hX, ← hY]
  exact ⟨hx, hQns.1, hq.symm.trans hEq⟩

open scoped Classical in
private theorem changedUniformization_x_eq_zero_of_mem_quotient (z : ℍ)
    (C : VariableChange ℂ) {b : ℂ}
    (hSource : C • (PeriodPair.ofTau z).weierstrassCurve = levelThreeIntegralTateSource b)
    (hr : C.r = ℘[PeriodPair.ofTau z] ((1 : ℂ) / 3))
    (ht : C.t = ℘'[PeriodPair.ofTau z] ((1 : ℂ) / 3) / 2) {w : ℂ}
    (hw : w ∈ (levelThreeQuotientPeriod z).lattice) :
    (levelThreeAffineCoords (levelThreeChangePointAddEquiv C hSource
      (cmUniformization (PeriodPair.ofTau z) w))).1 = 0 := by
  let L := PeriodPair.ofTau z
  let p : ℂ := 1 / 3
  let U := cmUniformization L
  let e := levelThreeChangePointAddEquiv C hSource
  have hp := one_third_notMem_source_lattice z
  have hnp : e (U p) ≠ 0 := by
    intro h
    exact hp ((cmUniformization_eq_zero_iff L p).mp (e.map_eq_zero_iff.mp h))
  have hcoords : levelThreeAffineCoords (e (U p)) = (0, 0) := by
    change levelThreeAffineCoords (levelThreeChangePointAddEquiv C hSource
      (cmUniformization L p)) = _
    rw [changeUniformization_coords L C hSource hp]
    simp [Affine.vcXInv, Affine.vcYInv, hr, ht, L]
  obtain ⟨hP, hmark⟩ := exists_eq_some_of_coords hnp hcoords
  obtain ⟨a, d, h⟩ := (mem_levelThreeQuotientPeriod_lattice z w).mp hw
  let j : ℤ := (d + 1) % 3 - 1
  have hdiv : 3 * ((d + 1) / 3) + j = d := by omega
  have hl : w - (j : ℂ) * p ∈ L.lattice := by
    rw [show L.lattice = cmPeriodSpan z from periodPair_ofTau_lattice z, mem_cmPeriodSpan]
    refine ⟨a, (d + 1) / 3, ?_⟩
    have ht := congrArg (fun k : ℤ ↦ (k : ℂ)) hdiv
    push_cast at ht
    dsimp only [p]
    linear_combination h + ht / 3
  have he : U w = U ((j : ℂ) * p) := by
    rw [← sub_eq_zero, ← map_sub]
    exact (cmUniformization_eq_zero_iff L _).mpr hl
  have hj : j = -1 ∨ j = 0 ∨ j = 1 := by omega
  change (levelThreeAffineCoords (e (U w))).1 = 0
  rw [he]
  rcases hj with hj | hj | hj
  · rw [hj]
    push_cast
    rw [neg_one_mul, map_neg, map_neg, hmark, Affine.Point.neg_some]
    rfl
  · rw [hj]
    push_cast
    rw [zero_mul, map_zero, map_zero]
    rfl
  · rw [hj]
    push_cast
    rw [one_mul, hcoords]

open scoped Classical in
/-- In normalized coordinates the actual analytic quotient has the integral
Vélu formulas at every affine point whose abscissa is nonzero. -/
theorem levelThreeChangedAnalyticQuotient_apply_some (z : ℍ) (C : VariableChange ℂ)
    {b : ℂ}
    (hSource : C • (PeriodPair.ofTau z).weierstrassCurve = levelThreeIntegralTateSource b)
    {V : WeierstrassCurve ℂ} (hTarget : C • (levelThreeQuotientPeriod z).weierstrassCurve = V)
    (hr : C.r = ℘[PeriodPair.ofTau z] ((1 : ℂ) / 3))
    (ht : C.t = ℘'[PeriodPair.ofTau z] ((1 : ℂ) / 3) / 2)
    (φ : (levelThreeIntegralTateSource b).toAffine.Point →+ V.toAffine.Point)
    (hφ : ∀ w, φ (levelThreeChangePointAddEquiv C hSource
      (cmUniformization (PeriodPair.ofTau z) w)) =
      levelThreeChangePointAddEquiv C hTarget (cmUniformization (levelThreeQuotientPeriod z) w))
    {x y : ℂ} (h : (levelThreeIntegralTateSource b).toAffine.Nonsingular x y) (hx : x ≠ 0) :
    ∃ hQ, φ (.some x y h) = .some (levelThreeTateQuotientX b x)
      (levelThreeIntegralTateQuotientY b x y) hQ := by
  let L := PeriodPair.ofTau z
  let M := levelThreeQuotientPeriod z
  let e := levelThreeChangePointAddEquiv C hSource
  let f := levelThreeChangePointAddEquiv C hTarget
  obtain ⟨P, hP⟩ := e.surjective (.some x y h)
  obtain ⟨w, rfl⟩ := cmUniformization_surjective L P
  have hwM : w ∉ M.lattice := by
    intro hw
    have hz := changedUniformization_x_eq_zero_of_mem_quotient z C hSource hr ht hw
    change (levelThreeAffineCoords (e (cmUniformization L w))).1 = 0 at hz
    rw [hP] at hz
    exact hx hz
  have hwL : w ∉ L.lattice := fun hl ↦ hwM (source_lattice_le_levelThreeQuotient z hl)
  obtain ⟨_, _, hXY⟩ := levelThree_changedAnalyticTarget_coordinates z C hSource hr ht hwM
  have hsrc := changeUniformization_coords L C hSource hwL
  change levelThreeAffineCoords (e (cmUniformization L w)) = _ at hsrc
  rw [hP] at hsrc
  have hXX := congrArg Prod.fst hsrc
  have hYY := congrArg Prod.snd hsrc
  dsimp only [levelThreeAffineCoords] at hXX hYY
  rw [← hXX, ← hYY] at hXY
  have hF : φ (.some x y h) = f (cmUniformization M w) := hP ▸ hφ w
  have hn : φ (.some x y h) ≠ 0 := by
    rw [hF]
    exact fun he ↦ hwM ((cmUniformization_eq_zero_iff M w).mp (f.map_eq_zero_iff.mp he))
  apply exists_eq_some_of_coords hn
  rw [hF]
  change levelThreeAffineCoords (levelThreeChangePointAddEquiv C hTarget (cmUniformization M w)) = _
  rw [changeUniformization_coords M C hTarget hwM]
  exact hXY

private theorem levelThree_changedTarget_equation (z : ℍ) (C : VariableChange ℂ) {b : ℂ}
    (hSource : C • (PeriodPair.ofTau z).weierstrassCurve = levelThreeIntegralTateSource b)
    (hr : C.r = ℘[PeriodPair.ofTau z] ((1 : ℂ) / 3))
    (ht : C.t = ℘'[PeriodPair.ofTau z] ((1 : ℂ) / 3) / 2) {w : ℂ}
    (hw : w ∉ (levelThreeQuotientPeriod z).lattice) :
    let M := levelThreeQuotientPeriod z
    (levelThreeIntegralTateTarget b).toAffine.Equation
      (Affine.vcXInv C (℘[M] w)) (Affine.vcYInv C (℘[M] w) (℘'[M] w / 2)) := by
  obtain ⟨hx, he, hxy⟩ := levelThree_changedAnalyticTarget_coordinates z C hSource hr ht hw
  dsimp only
  have hX := congrArg Prod.fst hxy
  have hY := congrArg Prod.snd hxy
  dsimp only at hX hY
  rw [hX, hY]
  exact levelThreeIntegralTateTarget_equation b _ _ hx he

private theorem exists_analyticEquation_y (L : PeriodPair) (x : ℂ) :
    ∃ y, L.weierstrassCurve.toAffine.Equation x y := by
  let Y := x ^ 3 + L.weierstrassCurve.a₄ * x + L.weierstrassCurve.a₆
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq Y (by decide : 0 < 2)
  refine ⟨y, (Affine.equation_iff x y).mpr ?_⟩
  simp only [toAffine, PeriodPair.weierstrassCurve_a₁, PeriodPair.weierstrassCurve_a₂,
    PeriodPair.weierstrassCurve_a₃, zero_mul, add_zero]
  exact hy

private theorem analyticEquation_lift (L : PeriodPair) {x y : ℂ}
    (h : L.weierstrassCurve.toAffine.Equation x y) :
    ∃ w ∉ L.lattice, ℘[L] w = x ∧ ℘'[L] w / 2 = y := by
  have hns := (Affine.equation_iff_nonsingular_of_Δ_ne_zero (x := x) (y := y)
    L.discriminant_ne_zero.weierstrassCurve_Δ_ne_zero).mp h
  obtain ⟨w, hw⟩ := cmUniformization_surjective L (.some x y hns)
  have hwL : w ∉ L.lattice := by
    intro h
    exact Affine.Point.some_ne_zero hns (hw.symm.trans ((cmUniformization_eq_zero_iff L w).mpr h))
  have hc := (cmUniformization_coords L hwL).symm.trans (congrArg levelThreeAffineCoords hw)
  exact ⟨w, hwL, congrArg Prod.fst hc, congrArg Prod.snd hc⟩

set_option maxHeartbeats 800000 in
-- Transporting all coefficients and affine coordinates uses a larger elaboration budget.
/-- The enlarged period pair for the actual mark `1/3`, after the same
Weierstrass variable change that normalizes that mark, is literally the
integral Tate quotient equation over the complex field. -/
theorem levelThree_changedAnalyticTarget_eq (z : ℍ) (C : VariableChange ℂ) {b : ℂ}
    (hSource : C • (PeriodPair.ofTau z).weierstrassCurve = levelThreeIntegralTateSource b)
    (hr : C.r = ℘[PeriodPair.ofTau z] ((1 : ℂ) / 3))
    (ht : C.t = ℘'[PeriodPair.ofTau z] ((1 : ℂ) / 3) / 2) :
    C • (levelThreeQuotientPeriod z).weierstrassCurve = levelThreeIntegralTateTarget b := by
  let L := PeriodPair.ofTau z
  let M := levelThreeQuotientPeriod z
  let T := C • M.weierstrassCurve
  let V := levelThreeIntegralTateTarget b
  have h₁ : T.a₁ = V.a₁ := by
    have hh := congrArg WeierstrassCurve.a₁ hSource
    simpa only [T, V, levelThreeIntegralTateSource, levelThreeIntegralTateTarget,
      variableChange_a₁, PeriodPair.weierstrassCurve_a₁] using hh
  have h₂ : T.a₂ = V.a₂ := by
    have hh := congrArg WeierstrassCurve.a₂ hSource
    simpa only [T, V, levelThreeIntegralTateSource, levelThreeIntegralTateTarget,
      variableChange_a₂, PeriodPair.weierstrassCurve_a₁,
      PeriodPair.weierstrassCurve_a₂] using hh
  have h₃ : T.a₃ = V.a₃ := by
    have hh := congrArg WeierstrassCurve.a₃ hSource
    simpa only [T, V, levelThreeIntegralTateSource, levelThreeIntegralTateTarget,
      variableChange_a₃, PeriodPair.weierstrassCurve_a₁,
      PeriodPair.weierstrassCurve_a₃] using hh
  have he (x : ℂ) : T.a₄ * x + T.a₆ = V.a₄ * x + V.a₆ := by
    obtain ⟨y, hy⟩ := exists_analyticEquation_y M (Affine.vcX C x)
    obtain ⟨w, hw, hxw, hyw⟩ := analyticEquation_lift M hy
    let yy := Affine.vcYInv C (Affine.vcX C x) y
    have htE : T.toAffine.Equation x yy := by
      apply (Affine.equation_variableChange_iff (C := C)
        (W := M.weierstrassCurve.toAffine) x yy).mpr
      have yy_eq : Affine.vcY C x yy = y := by
        have h := Affine.vcY_vcYInv (C := C) (Affine.vcX C x) y
        rw [Affine.vcXInv_vcX] at h
        exact h
      rw [yy_eq]
      exact hy
    have hvE := levelThree_changedTarget_equation z C hSource hr ht hw
    change V.toAffine.Equation (Affine.vcXInv C (℘[M] w))
      (Affine.vcYInv C (℘[M] w) (℘'[M] w / 2)) at hvE
    rw [hxw, hyw, Affine.vcXInv_vcX] at hvE
    change V.toAffine.Equation x yy at hvE
    rw [Affine.equation_iff] at htE hvE
    change yy ^ 2 + T.a₁ * x * yy + T.a₃ * yy =
      x ^ 3 + T.a₂ * x ^ 2 + T.a₄ * x + T.a₆ at htE
    change yy ^ 2 + V.a₁ * x * yy + V.a₃ * yy =
      x ^ 3 + V.a₂ * x ^ 2 + V.a₄ * x + V.a₆ at hvE
    rw [h₁, h₂, h₃] at htE
    linear_combination hvE - htE
  have h₆ : T.a₆ = V.a₆ := by simpa using he 0
  have h₄ : T.a₄ = V.a₄ := by simpa [h₆] using he 1
  exact WeierstrassCurve.ext h₁ h₂ h₃ h₄ h₆

open P2MW.S_PeriodPair_scale_lattice_eq_of_pow_four_eq_one_or_g2_eq_zero.PeriodPair in
/-- The `j`-invariant of the actual enlarged period lattice is `j(3τ)`. -/
theorem levelThreeQuotientPeriod_j (z : ℍ) :
    let M := levelThreeQuotientPeriod z
    letI := periodPair_isElliptic M
    M.weierstrassCurve.j = modularJ (scalePoint 3 (by decide) z) := by
  let L := PeriodPair.ofTau (scalePoint 3 (by decide) z)
  let u : ℂˣ := Units.mk0 ((1 : ℂ) / 3) (by norm_num)
  let C : VariableChange ℂ := ⟨u, 0, 0, 0⟩
  let := periodPair_isElliptic L
  let := periodPair_isElliptic (L.scale u)
  have h : (L.scale u).weierstrassCurve = C • L.weierstrassCurve := by
    apply WeierstrassCurve.ext
    · simp [variableChange_a₁, C]
    · simp [variableChange_a₂, C]
    · simp [variableChange_a₃, C]
    · rw [PeriodPair.weierstrassCurve_a₄, variableChange_a₄]
      rw [ScaleUnits.g₂_scale]
      simp [C, Units.val_inv_eq_inv_val, inv_pow, div_eq_mul_inv, mul_assoc]
    · rw [PeriodPair.weierstrassCurve_a₆, variableChange_a₆]
      rw [ScaleUnits.g₃_scale]
      simp [C, Units.val_inv_eq_inv_val, inv_pow, div_eq_mul_inv, mul_assoc]
  change (L.scale u).weierstrassCurve.j = _
  rw [modularJ, ← PeriodPair.jLattice_ofTau, ← periodPair_j L,
    ← variableChange_j L.weierstrassCurve C]
  simp_rw [j_eq, h]

open scoped Classical in
/-- The composite of the original model change and the integral change
centred at the mark is centred at the same point in analytic coordinates. -/
theorem levelThree_compositeChange_mark_coordinates (A : ValuationSubring ℂ)
    (z : ℍ) (W : WeierstrassCurve A) (C : VariableChange A) (γ : VariableChange ℂ)
    (hγ : γ • (PeriodPair.ofTau z).weierstrassCurve = W.map A.subtype)
    (hP : (W.map A.subtype).toAffine.Nonsingular (C.r : ℂ) (C.t : ℂ))
    (h : levelThreeChangePointAddEquiv γ hγ (cmUniformization (PeriodPair.ofTau z) (1 / 3)) =
      .some (C.r : ℂ) (C.t : ℂ) hP) :
    (C.map A.subtype * γ).r = ℘[PeriodPair.ofTau z] ((1 : ℂ) / 3) ∧
    (C.map A.subtype * γ).t = ℘'[PeriodPair.ofTau z] ((1 : ℂ) / 3) / 2 := by
  let L := PeriodPair.ofTau z
  let p : ℂ := 1 / 3
  have hc := changeUniformization_coords L γ hγ (one_third_notMem_source_lattice z)
  change levelThreeAffineCoords
    (levelThreeChangePointAddEquiv γ hγ (cmUniformization L p)) = _ at hc
  rw [h] at hc
  have hr := congrArg Prod.fst hc
  have ht := congrArg Prod.snd hc
  dsimp only [levelThreeAffineCoords] at hr ht
  constructor
  · rw [VariableChange.mul_def]
    change (C.r : ℂ) * (γ.u : ℂ) ^ 2 + γ.r = _
    rw [hr]
    simpa only [Affine.vcX, mul_comm] using Affine.vcX_vcXInv (C := γ) (℘[L] p)
  · rw [VariableChange.mul_def]
    change (C.t : ℂ) * (γ.u : ℂ) ^ 3 + (C.r : ℂ) * γ.s * (γ.u : ℂ) ^ 2 + γ.t = _
    rw [hr, ht]
    have hv := Affine.vcY_vcYInv (C := γ) (℘[L] p) (℘'[L] p / 2)
    unfold Affine.vcY at hv
    linear_combination hv

open scoped Classical in
/-- Over an ordinary valuation-ring model, the very same complex level-three mark
and its analytic quotient admit the explicit integral Tate equations. The residue
abscissa still gives the parameter of this marked characteristic-two quotient. -/
theorem exists_integral_levelThreeAnalyticTateReduction (A : ValuationSubring ℂ)
    [CharP (ResidueField A) 2] (z : ℍ) (W : WeierstrassCurve A)
    (hΔ : (W.map (residue A)).Δ ≠ 0) (ha₁ : residue A W.a₁ ≠ 0)
    (γ : VariableChange ℂ) (hγ : γ • (PeriodPair.ofTau z).weierstrassCurve = W.map A.subtype) :
    let L := PeriodPair.ofTau z
    let M := levelThreeQuotientPeriod z
    let p : ℂ := 1 / 3
    let V := W.map A.subtype
    let R := W.map (residue A)
    ∃ (r t b : A) (C : VariableChange A) (hP : V.toAffine.Nonsingular (r : ℂ) (t : ℂ)),
      levelThreeChangePointAddEquiv γ hγ (cmUniformization L p) = .some (r : ℂ) (t : ℂ) hP ∧
      C.r = r ∧ C.t = t ∧
      C • W = levelThreeIntegralTateSource b ∧
      (C.map A.subtype * γ) • M.weierstrassCurve = (levelThreeIntegralTateTarget b).map A.subtype ∧
      residue A b ≠ 0 ∧ residue A b + 1 ≠ 0 ∧
      levelThreeMarkedCoordinate R (residue A r) =
        levelThreeMarkedCoordinate (levelThreeTateCurve (residue A b)) 0 := by
  let L := PeriodPair.ofTau z
  let M := levelThreeQuotientPeriod z
  let p : ℂ := 1 / 3
  let V := W.map A.subtype
  let R := W.map (residue A)
  let e := levelThreeChangePointAddEquiv γ hγ
  let P := e (cmUniformization L p)
  let x := Affine.vcXInv γ (℘[L] p)
  let y := Affine.vcYInv γ (℘[L] p) (℘'[L] p / 2)
  have hp := one_third_notMem_source_lattice z
  have hn : P ≠ 0 := fun he ↦ hp ((cmUniformization_eq_zero_iff L p).mp (by simpa [P] using he))
  have hcoords : levelThreeAffineCoords P = (x, y) := changeUniformization_coords L γ hγ hp
  obtain ⟨hP, he⟩ := exists_eq_some_of_coords hn hcoords
  have horder : addOrderOf P = 3 := by
    rw [show P = e (cmUniformization L p) from rfl, e.addOrderOf_eq]
    exact addOrderOf_cmUniformization_one_third z
  rw [he] at horder
  obtain ⟨b, C, hr, ht, hC, hR, hb, h₁⟩ :=
    exists_integral_levelThreeTateNormalization A W hΔ ha₁ hP horder
  have hSource : (C.map A.subtype * γ) • L.weierstrassCurve =
      levelThreeIntegralTateSource (b : ℂ) := by
    rw [← smul_smul, hγ, map_variableChange, hC]
    simp [levelThreeIntegralTateSource, WeierstrassCurve.map]
  have hr' : (C.r : ℂ) = x := hr
  have ht' : (C.t : ℂ) = y := ht
  obtain ⟨hpr, he'⟩ := exists_eq_some_of_coords hn
    (show levelThreeAffineCoords P = ((C.r : ℂ), (C.t : ℂ)) by rw [hr', ht']; exact hcoords)
  obtain ⟨hx, hy⟩ := levelThree_compositeChange_mark_coordinates A z W C γ hγ hpr he'
  have hT := levelThree_changedAnalyticTarget_eq z (C.map A.subtype * γ) hSource hx hy
  have htgt : (levelThreeIntegralTateTarget b).map A.subtype =
      levelThreeIntegralTateTarget (b : ℂ) := by
    ext <;> simp only [map_a₁, map_a₂, map_a₃, map_a₄, map_a₆, levelThreeIntegralTateTarget,
      map_mul, map_ofNat, map_neg, map_sub, map_pow, map_zero, map_one] <;> rfl
  refine ⟨C.r, C.t, b, C, hpr, he', rfl, rfl, hC, hT.trans htgt.symm, hb, h₁, ?_⟩
  have hh := (levelThreeMarkedCoordinate_variableChange R (C.map (residue A)) 0).symm
  change C.map (residue A) • R = _ at hR
  simpa only [hR, mul_zero, zero_add, VariableChange.map_r] using hh

end NewmanParity
