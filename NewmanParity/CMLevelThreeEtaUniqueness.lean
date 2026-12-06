import NewmanParity.CMLevelThreeTranslation
import NewmanParity.CMOrientedPrimeClasses
import NewmanParity.CMPrimeIsogenyModel
import NewmanParity.LevelThreeEtaFibers
import Theorems.Thm_PeriodPair_jLattice_ofTau

/-!
# The ordered pair determines the actual split CM eta coordinate

Every nonzero candidate lifts to an actual upper-half-plane point. Its
source invariant makes it a CM form of the same discriminant, and its
maximal-order target makes the marked degree-three direction horizontal.
The two horizontal directions have different target classes, so the
candidate equals the marked value.
-/

open NumberField UpperHalfPlane
open scoped PeriodPair MatrixGroups

namespace NewmanParity

private theorem exists_cmPeriodSpan_homothety_of_modularJ_eq (z w : ℍ)
    (h : modularJ z = modularJ w) : ∃ u : ℂˣ, ∀ x : ℂ,
      x ∈ cmPeriodSpan z ↔ ∃ y ∈ cmPeriodSpan w, (u : ℂ) * y = x := by
  have hj : (PeriodPair.ofTau w).jLattice = (PeriodPair.ofTau z).jLattice := by
    rw [PeriodPair.jLattice_ofTau, PeriodPair.jLattice_ofTau]
    exact h.symm
  obtain ⟨u, hu⟩ := exists_scale_lattice_eq_of_jLattice_eq _ _ hj
  refine ⟨u, fun x ↦ ?_⟩
  rw [← periodPair_ofTau_lattice z, ← hu, mem_periodPair_scale_iff,
    periodPair_ofTau_lattice]

/-- Equality of classical `j`-invariants is exactly integral modular equivalence. -/
theorem modularJ_eq_iff_exists_sl_smul (z w : ℍ) : modularJ z = modularJ w ↔
    ∃ g : SL(2, ℤ), g • z = w := by
  constructor
  · intro h
    obtain ⟨u, hu⟩ := exists_cmPeriodSpan_homothety_of_modularJ_eq z w h
    exact exists_sl_smul_of_cmPeriodSpan_homothety z w u hu
  · rintro ⟨g, rfl⟩
    exact (modularJ_smul g z).symm

private theorem cmPeriodSpan_stable_of_modularJ_eq {D : ℕ} (Q : PositiveCMForm D)
    (hd : 0 < D) (hD : D % 24 = 23) (z : ℍ) (h : modularJ z = modularJ (Q.point hd))
    {x : ℂ} (hx : x ∈ cmPeriodSpan z) :
    cmComplexEmbedding D QuadraticAlgebra.omega * x ∈ cmPeriodSpan z := by
  obtain ⟨u, hu⟩ := exists_cmPeriodSpan_homothety_of_modularJ_eq z _ h
  obtain ⟨y, hy, rfl⟩ := (hu x).mp hx
  exact (hu _).mpr ⟨_, Q.span_stable hd hD hy, mul_left_comm _ _ _⟩

/-- If the scaled period of a positive CM form has maximal-order CM of the
same discriminant, its leading coefficient is divisible by the scale. -/
theorem PositiveCMForm.dvd_leading_of_modularJ_scalePoint_eq {D n : ℕ}
    (Q R : PositiveCMForm D) (hd : 0 < D) (hD : D % 24 = 23) (hn : 0 < n)
    (h : modularJ (scalePoint n hn (Q.point hd)) = modularJ (R.point hd)) :
    (n : ℤ) ∣ Q.a := by
  have h1 : (1 : ℂ) ∈ cmPeriodSpan (scalePoint n hn (Q.point hd)) := by
    exact Submodule.subset_span (by simp)
  have hΩ := cmPeriodSpan_stable_of_modularJ_eq R hd hD _ h h1
  rw [mul_one] at hΩ
  obtain ⟨r, s, hrs⟩ := (mem_cmPeriodSpan _ _).mp hΩ
  rw [coe_scalePoint, ← mul_assoc] at hrs
  have he : ((r * (n : ℤ) : ℤ) : ℂ) * (Q.point hd : ℂ) + (s : ℂ) =
      (Q.a : ℂ) * (Q.point hd : ℂ) + (Q.orderConstant : ℂ) := by
    push_cast
    exact hrs.trans (Q.embeddedOmega hd hD)
  exact ⟨r, by rw [mul_comm]; exact (cmPeriod_int_coordinates_inj _ he).1.symm⟩

/-- At three the selected prime ideal depends only on the residue of the order multiplier. -/
theorem cmOrientedFractionalIdeal_eq_of_eq_modThree (D : ℕ) (hD : D % 24 = 23)
    (hsq : Squarefree D) (m k : ℤ) (hm : (m : ZMod 3) ^ 2 - m + (cmShift D : ZMod 3) = 0)
    (h : (m : ZMod 3) = (k : ZMod 3)) :
    cmOrientedFractionalIdeal D hD hsq 3 (by decide) m =
      cmOrientedFractionalIdeal D hD hsq 3 (by decide) k := by
  apply Units.ext
  rw [coe_cmOrientedFractionalIdeal, coe_cmOrientedFractionalIdeal,
    cmOrientedIdeal_eq_of_eq_mod D hD hsq 3 m k hm h]

private theorem cmOrientedFractionalIdeal_class_eq_imp_modThree (D : ℕ)
    (hD : D % 24 = 23) (hsq : Squarefree D) (m k : ℤ)
    (hm : (m : ZMod 3) ^ 2 - m + (cmShift D : ZMod 3) = 0)
    (hk : (k : ZMod 3) ^ 2 - k + (cmShift D : ZMod 3) = 0)
    (h : ClassGroup.mk (CMField D) (cmOrientedFractionalIdeal D hD hsq 3 (by decide) m) =
      ClassGroup.mk (CMField D) (cmOrientedFractionalIdeal D hD hsq 3 (by decide) k)) :
    (m : ZMod 3) = k := by
  have hs := cmShift_zmod_eq_zero_of_eq_two_or_three D 3 hD (Or.inr rfl)
  have hcases (x : ZMod 3) (hx : x ^ 2 - x + (cmShift D : ZMod 3) = 0) :
      x = 0 ∨ x = 1 := by
    have hmul : x * (x - 1) = 0 := by rw [hs] at hx; linear_combination hx
    simpa only [mul_eq_zero, sub_eq_zero] using hmul
  have h01 := cmOrientedFractionalIdeal_class_zero_ne_one D 3 hD hsq (Or.inr rfl) (by decide)
  rcases hcases _ hm with hm' | hm' <;> rcases hcases _ hk with hk' | hk'
  · exact hm'.trans hk'.symm
  · rw [cmOrientedFractionalIdeal_eq_of_eq_modThree D hD hsq m 0 hm (by simpa using hm'),
      cmOrientedFractionalIdeal_eq_of_eq_modThree D hD hsq k 1 hk (by simpa using hk')] at h
    exact (h01 h).elim
  · rw [cmOrientedFractionalIdeal_eq_of_eq_modThree D hD hsq m 1 hm (by simpa using hm'),
      cmOrientedFractionalIdeal_eq_of_eq_modThree D hD hsq k 0 hk (by simpa using hk')] at h
    exact (h01 h.symm).elim
  · exact hm'.trans hk'.symm

/-- At degree three the rescaled CM form has period ratio `3z`. -/
theorem point_scalePeriods_three {D : ℕ} (Q : PositiveCMForm D) (hd : 0 < D)
    (hQ : (3 : ℤ) ∣ Q.a) : (Q.scalePeriods 3 (by decide) hQ).point hd =
    scalePoint 3 (by decide) (Q.point hd) := by
  apply UpperHalfPlane.ext
  simpa only [Int.cast_ofNat, coe_scalePoint, Nat.cast_ofNat] using
    Q.point_scalePeriods hd 3 (by decide) hQ

/-- A nonzero root of the two ordered rational `j`-equations at an actual
split CM form is its genuine eta coordinate. -/
theorem PositiveCMForm.eq_levelThreeAnalyticT_of_j_pair {D : ℕ} (Q : PositiveCMForm D)
    (hd : 0 < D) (hD : D % 24 = 23) (hsq : Squarefree D) (hQ : (3 : ℤ) ∣ Q.a)
    {c : ℂ} (hc : c ≠ 0)
    (hsource : levelThreeSourceJ c = modularJ (Q.point hd))
    (htarget : levelThreeTargetJ c = modularJ (scalePoint 3 (by decide) (Q.point hd))) :
    c = levelThreeAnalyticT (Q.point hd) := by
  obtain ⟨w, rfl⟩ := exists_levelThreeAnalyticT_eq c hc
  rw [← modularJ_eq_levelThreeSourceJ] at hsource
  obtain ⟨g, hg⟩ := (modularJ_eq_iff_exists_sl_smul _ _).mp hsource.symm
  let R := Q.slTransform hd g
  have hRw : R.point hd = w := (Q.point_slTransform hd g).trans hg
  rw [← hRw] at htarget ⊢
  rw [← modularJ_scaleThree_eq_levelThreeTargetJ] at htarget
  have ht : modularJ (scalePoint 3 (by decide) (R.point hd)) =
      modularJ ((Q.scalePeriods 3 (by decide) hQ).point hd) := by
    rwa [point_scalePeriods_three]
  have hR := R.dvd_leading_of_modularJ_scalePoint_eq _ hd hD (by decide) ht
  have hclass : R.idealClass hd hD hsq = Q.idealClass hd hD hsq :=
    ((Q.idealClass_eq_iff R hd hD hsq).mpr ⟨g, hg.trans hRw.symm⟩).symm
  have hclass' : (R.scalePeriods 3 (by decide) hR).idealClass hd hD hsq =
      (Q.scalePeriods 3 (by decide) hQ).idealClass hd hD hsq := by
    apply cmClassJ_injective D
    simpa only [PositiveCMForm.cmClassJ_idealClass, modularJ, point_scalePeriods_three]
      using htarget
  have ha := R.idealClass_scalePeriods hd hD hsq 3 (by decide) (by decide) hR
  have hb := Q.idealClass_scalePeriods hd hD hsq 3 (by decide) (by decide) hQ
  simp only [Nat.cast_ofNat] at ha hb
  rw [ha, hb, hclass, div_eq_mul_inv, div_eq_mul_inv] at hclass'
  have he := inv_injective (mul_left_cancel hclass')
  exact R.levelThreeAnalyticT_eq_of_idealClass_eq Q hd hD hsq hR hQ
    (cmOrientedFractionalIdeal_class_eq_imp_modThree D hD hsq _ _
      (R.orderConstant_root_mod hD 3 hR) (Q.orderConstant_root_mod hD 3 hQ) he) hclass

end NewmanParity
