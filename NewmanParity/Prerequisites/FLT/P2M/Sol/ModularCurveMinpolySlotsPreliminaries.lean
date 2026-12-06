-- Modified for NewmanParity's Lean 4.37.0-rc2 port of the FLT prerequisites.
import Definitions.Def_ModularCurve_X0
import Definitions.Def_ModularCurve_LaurentCoeff
import Definitions.Def_ModularCurve_PhiGen
import Theorems.Thm_ModularCurve_coeffMap_qExpand
import Theorems.Thm_ModularCurve_PhiGen_splits_prime_at_slot
import Theorems.Thm_ModularCurve_exists_phiIrreducible_evalSymm
import Theorems.Thm_ModularCurve_finrank_adjoin_jqN_eq_of_prime
import Theorems.Thm_ModularCurve_dedekindPsi_prime_pow
import Theorems.Thm_ModularCurve_dedekindPsi_mul_of_coprime
import Theorems.Thm_ModularCurve_functionFieldGeneration_of_squarefree
import Theorems.Thm_ModularCurve_functionFieldGeneration_iff_full_eq
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.FieldTheory.Extension
import Mathlib.Data.Nat.Factorization.Induction
import P2M.Util
set_option synthInstance.maxHeartbeats 200000

namespace P2MW.S_ModularCurve_minpoly_jqN_map_eq_prod_slots
attribute [-simp] ModularForm.val_heckeDiagMatrix ModularForm.heckeU_zero ModularForm.heckeU_zero_left ModularForm.heckeT_zero ModularForm.val_heckeMatrix ModularForm.heckeMatrix_zero ModularForm.heckeT_zero_left ModularForm.heckeDiagMatrix_zero ModularForm.val_upperTriangularGL

set_option autoImplicit false

noncomputable section

p2m_open "ModularCurve~dedekindPsi_prime~coeffEmb_qExpand~jqN_prime_not_mem_adjoin P2MW.S_ModularCurve_minpoly_jqN_map_eq_prod_slots.ModularCurve ModularCurve.PhiGen"
open scoped IntermediateField

namespace ModularCurve
p2m_export "ModularCurve" "qExpand qExpand_coeff_mul qExpand_coeff_of_not_dvd qExpand_one_apply qExpand_congr qExpand_qExpand jq coeff_jq_neg_one coeff_jq_of_lt jqN dedekindPsi dedekindPsi_one evalAtJ_X ModularPolynomialData modularFunctionField jq_mem jGen modularFunctionFieldFull jqd_mem_full modularFunctionField_le_full coeffEmb coeffEmb_coeff qTwist qTwist_coeff qTwist_one_apply qTwist_qTwist qTwist_qExpand EvalSymm coeffMap_qExpand PhiGen.splits_prime_at_slot exists_phiIrreducible_evalSymm finrank_adjoin_jqN_eq_of_prime dedekindPsi_prime_pow dedekindPsi_mul_of_coprime functionFieldGeneration_of_squarefree functionFieldGeneration_iff_full_eq"
namespace W1
p2m_open "ModularCurve~dedekindPsi_prime~coeffEmb_qExpand~jqN_prime_not_mem_adjoin"

variable {K : Type*} [Field K] [Algebra ℚ K]

def TS (K : Type*) [Field K] [Algebra ℚ K] (e : ℕ) [NeZero e] (u : Kˣ) : LaurentSeries K :=
  qExpand K e (qTwist u (coeffEmb K jq))

theorem TS_coeff_mul (e : ℕ) [NeZero e] (u : Kˣ) (n : ℤ) :
    (TS K e u).coeff ((e : ℤ) * n) = ((u ^ n : Kˣ) : K) * algebraMap ℚ K (jq.coeff n) := by
  rw [TS, qExpand_coeff_mul, qTwist_coeff, coeffEmb_coeff]

theorem TS_coeff_of_not_dvd (e : ℕ) [NeZero e] (u : Kˣ) {k : ℤ} (hk : ¬ (e : ℤ) ∣ k) :
    (TS K e u).coeff k = 0 := by
  exact qExpand_coeff_of_not_dvd (R := K) (N := e) _ hk

theorem TS_coeff_neg (e : ℕ) [NeZero e] (u : Kˣ) : (TS K e u).coeff (-(e : ℤ)) = ((u⁻¹ : Kˣ) : K) := by
  have h := TS_coeff_mul (K := K) e u (-1)
  rw [mul_neg_one] at h
  rw [h, coeff_jq_neg_one, map_one, mul_one, zpow_neg_one]

theorem TS_coeff_of_lt (e : ℕ) [NeZero e] (u : Kˣ) {k : ℤ} (hk : k < -(e : ℤ)) : (TS K e u).coeff k = 0 := by
  by_cases hd : (e : ℤ) ∣ k
  · obtain ⟨n, rfl⟩ := hd
    have he : (0 : ℤ) < e := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne e)
    have hn : n < -1 := by
      by_contra hcon
      push Not at hcon
      have : -(e : ℤ) ≤ (e : ℤ) * n := by nlinarith
      exact absurd hk (not_lt.mpr this)
    rw [TS_coeff_mul, coeff_jq_of_lt hn, map_zero, mul_zero]
  · exact TS_coeff_of_not_dvd e u hd

theorem TS_ne_zero (e : ℕ) [NeZero e] (u : Kˣ) : TS K e u ≠ 0 := by
  intro h
  have := TS_coeff_neg (K := K) e u
  rw [h, HahnSeries.coeff_zero] at this
  exact (u⁻¹).ne_zero this.symm

theorem TS_injective {e e' : ℕ} [NeZero e] [NeZero e'] {u u' : Kˣ} (h : TS K e u = TS K e' u') :
    e = e' ∧ u = u' := by
  have key : ∀ {a a' : ℕ} [NeZero a] [NeZero a'] {v v' : Kˣ}, TS K a v = TS K a' v' → a ≤ a' := by
    intro a a' _ _ v v' hh
    by_contra hlt
    push Not at hlt
    have h1 := TS_coeff_neg (K := K) a v
    have hlt' : (-(a : ℤ)) < -(a' : ℤ) := by
      have : (a' : ℤ) < a := by exact_mod_cast hlt
      omega
    have h2 : (TS K a' v').coeff (-(a : ℤ)) = 0 := TS_coeff_of_lt a' v' hlt'
    rw [← hh, h1] at h2
    exact (v⁻¹).ne_zero h2
  have hee : e = e' := le_antisymm (key h) (key h.symm)
  subst hee
  refine ⟨rfl, ?_⟩
  have h1 := TS_coeff_neg (K := K) e u
  rw [h, TS_coeff_neg] at h1
  exact (inv_injective (Units.val_injective h1)).symm

theorem qTwist_TS (v : Kˣ) (e : ℕ) [NeZero e] (u : Kˣ) : qTwist v (TS K e u) = TS K e (v ^ (e : ℤ) * u) := by
  rw [TS, qTwist_qExpand, qTwist_qTwist]; rfl

theorem qExpand_TS (m e : ℕ) [NeZero m] [NeZero e] (u : Kˣ) : qExpand K m (TS K e u) = TS K (m * e) u := by
  rw [TS, qExpand_qExpand]; rfl

theorem TS_congr {e e' : ℕ} [NeZero e] [NeZero e'] (h : e = e') (u : Kˣ) : TS K e u = TS K e' u := by
  subst h; rfl

theorem coeffEmb_qExpand (n : ℕ) [NeZero n] (x : LaurentSeries ℚ) :
    coeffEmb K (qExpand ℚ n x) = qExpand K n (coeffEmb K x) :=
  coeffMap_qExpand (algebraMap ℚ K) n x

theorem iota_jqN (N d : ℕ) [NeZero N] [NeZero d] :
    coeffEmb K (qExpand ℚ N (jqN d)) = TS K (N * d) 1 := by
  rw [jqN, coeffEmb_qExpand, coeffEmb_qExpand, qExpand_qExpand, TS, qTwist_one_apply]

theorem iota_jq (N : ℕ) [NeZero N] : coeffEmb K (qExpand ℚ N jq) = TS K N 1 := by
  rw [coeffEmb_qExpand, TS, qTwist_one_apply]

theorem conj_zero_eq (p : ℕ) [Fact p.Prime] (ζ : Kˣ) : conj p ζ (0 : Fin (p + 1)) = TS K (p * p) 1 := by
  rw [conj_zero, TS, qTwist_one_apply]

theorem conj_succ_eq (p : ℕ) [Fact p.Prime] (ζ : Kˣ) (b : Fin p) : conj p ζ b.succ = TS K 1 (ζ ^ (b : ℕ)) := by
  rw [conj_succ, TS, qExpand_one_apply]

theorem qTwist_iota_of_pow_eq_one (N : ℕ) [NeZero N] (v : Kˣ) (hv : v ^ N = 1) (x : LaurentSeries ℚ) :
    qTwist v (coeffEmb K (qExpand ℚ N x)) = coeffEmb K (qExpand ℚ N x) := by
  rw [coeffEmb_qExpand, qTwist_qExpand]
  have : v ^ (N : ℤ) = 1 := by exact_mod_cast hv
  rw [this, qTwist_one_apply]

end ModularCurve.W1

namespace ModularCurve
p2m_export "ModularCurve" "qExpand qExpand_coeff_mul qExpand_coeff_of_not_dvd qExpand_one_apply qExpand_congr qExpand_qExpand jq coeff_jq_neg_one coeff_jq_of_lt jqN dedekindPsi dedekindPsi_one evalAtJ_X ModularPolynomialData modularFunctionField jq_mem jGen modularFunctionFieldFull jqd_mem_full modularFunctionField_le_full coeffEmb coeffEmb_coeff qTwist qTwist_coeff qTwist_one_apply qTwist_qTwist qTwist_qExpand EvalSymm coeffMap_qExpand PhiGen.splits_prime_at_slot exists_phiIrreducible_evalSymm finrank_adjoin_jqN_eq_of_prime dedekindPsi_prime_pow dedekindPsi_mul_of_coprime functionFieldGeneration_of_squarefree functionFieldGeneration_iff_full_eq"
namespace W1
p2m_open "ModularCurve~dedekindPsi_prime~coeffEmb_qExpand~jqN_prime_not_mem_adjoin"

variable {K : Type*} [Field K] [Algebra ℚ K]

def qTwistEquiv (u : Kˣ) : LaurentSeries K ≃+* LaurentSeries K where
  toFun := qTwist u
  invFun := qTwist u⁻¹
  left_inv := fun f => by
    show qTwist u⁻¹ (qTwist u f) = f
    rw [qTwist_qTwist, inv_mul_cancel, qTwist_one_apply]
  right_inv := fun f => by
    show qTwist u (qTwist u⁻¹ f) = f
    rw [qTwist_qTwist, mul_inv_cancel, qTwist_one_apply]
  map_mul' := map_mul _
  map_add' := map_add _

omit [Algebra ℚ K] in
@[scoped simp] theorem qTwistEquiv_apply (u : Kˣ) (f : LaurentSeries K) : qTwistEquiv u f = qTwist u f := rfl

omit [Algebra ℚ K] in
theorem coe_qTwistEquiv (u : Kˣ) : ((qTwistEquiv u : LaurentSeries K ≃+* LaurentSeries K) : LaurentSeries K →+* LaurentSeries K) = qTwist u :=
  RingHom.ext fun _ => rfl

theorem qTwist_TS_one_cycle (ζ : Kˣ) {p : ℕ} (hζp : ζ ^ p = 1) (b : ℕ) :
    qTwist ζ (TS K 1 (ζ ^ b)) = TS K 1 (ζ ^ ((b + 1) % p)) := by
  rw [qTwist_TS]
  congr 1
  have : ζ ^ ((1 : ℕ) : ℤ) * ζ ^ b = ζ ^ (b + 1) := by rw [zpow_natCast, pow_one, pow_succ']
  rw [this]
  conv_lhs => rw [← Nat.mod_add_div (b + 1) p, pow_add, pow_mul, hζp, one_pow, mul_one]

theorem phiProd_conj_eq (p : ℕ) [Fact p.Prime] (ζ : Kˣ) :
    phiProd p (conj p ζ) = (Polynomial.X - Polynomial.C (TS K (p * p) 1)) *
      ∏ b ∈ Finset.range p, (Polynomial.X - Polynomial.C (TS K 1 (ζ ^ b))) := by
  rw [phiProd, Fin.prod_univ_succ, conj_zero_eq]
  congr 1
  rw [← Fin.prod_univ_eq_prod_range (fun b => Polynomial.X - Polynomial.C (TS K 1 (ζ ^ b))) p]
  refine Finset.prod_congr rfl fun b _ => ?_
  rw [conj_succ_eq]

theorem roots_phiProd_conj (p : ℕ) [Fact p.Prime] (ζ : Kˣ) :
    (phiProd p (conj p ζ)).roots = TS K (p * p) 1 ::ₘ (Multiset.range p).map (fun b => TS K 1 (ζ ^ b)) := by
  classical
  rw [phiProd_conj_eq]
  have h1 : (Polynomial.X - Polynomial.C (TS K (p * p) 1) : Polynomial (LaurentSeries K)) ≠ 0 :=
    Polynomial.X_sub_C_ne_zero _
  have h2 : (∏ b ∈ Finset.range p, (Polynomial.X - Polynomial.C (TS K 1 (ζ ^ b)))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun b _ => Polynomial.X_sub_C_ne_zero _
  rw [Polynomial.roots_mul (mul_ne_zero h1 h2), Polynomial.roots_X_sub_C, Finset.prod_eq_multiset_prod,
    Finset.range_val]
  have hm : (Multiset.map (fun b => Polynomial.X - Polynomial.C (TS K 1 (ζ ^ b))) (Multiset.range p)) =
      ((Multiset.range p).map (fun b => TS K 1 (ζ ^ b))).map (fun a => Polynomial.X - Polynomial.C a) := by
    rw [Multiset.map_map]; rfl
  rw [hm, Polynomial.roots_multiset_prod_X_sub_C, Multiset.singleton_add]

theorem roots_phiProd_conj_nodup (p : ℕ) [hp : Fact p.Prime] (ζ : Kˣ) (hζ : IsPrimitiveRoot (ζ : K) p) :
    (TS K (p * p) 1 ::ₘ (Multiset.range p).map (fun b => TS K 1 (ζ ^ b))).Nodup := by
  refine Multiset.nodup_cons.mpr ⟨?_, ?_⟩
  · intro hmem
    obtain ⟨b, -, hb⟩ := Multiset.mem_map.mp hmem
    have := (TS_injective hb).1
    have h2 := hp.out.two_le
    nlinarith
  · refine (Multiset.nodup_range p).map_on fun b hb b' hb' hbb' => ?_
    rw [Multiset.mem_range] at hb hb'
    have hu := (TS_injective hbb').2
    have hζu : IsPrimitiveRoot ζ p := IsPrimitiveRoot.coe_units_iff.mp hζ
    exact hζu.pow_inj hb hb' hu

theorem exists_isPrimitiveRoot_cyclotomicField (N : ℕ) [NeZero N] :
    ∃ z : CyclotomicField N ℚ, IsPrimitiveRoot z N := by
  haveI : NeZero ((N : ℕ) : ℚ) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne N)⟩
  haveI : IsCyclotomicExtension {N} ℚ (CyclotomicField N ℚ) := CyclotomicField.isCyclotomicExtension N ℚ
  exact IsCyclotomicExtension.exists_isPrimitiveRoot ℚ (CyclotomicField N ℚ) (Set.mem_singleton N) (NeZero.ne N)

def cycUnit (N : ℕ) [NeZero N] : (CyclotomicField N ℚ)ˣ :=
  ((exists_isPrimitiveRoot_cyclotomicField N).choose_spec.isUnit (NeZero.ne N)).unit

theorem cycUnit_spec (N : ℕ) [NeZero N] :
    IsPrimitiveRoot ((cycUnit N : (CyclotomicField N ℚ)ˣ) : CyclotomicField N ℚ) N := by
  rw [cycUnit, IsUnit.unit_spec]
  exact (exists_isPrimitiveRoot_cyclotomicField N).choose_spec

theorem cycUnit_pow (N : ℕ) [NeZero N] : cycUnit N ^ N = 1 :=
  Units.ext (by rw [Units.val_pow_eq_pow_val, (cycUnit_spec N).pow_eq_one, Units.val_one])

end ModularCurve.W1
p2m_reactivate "P2MW.S_ModularCurve_minpoly_jqN_map_eq_prod_slots.ModularCurve P2MW.S_ModularCurve_minpoly_jqN_map_eq_prod_slots.ModularCurve.W1"
p2m_reactivate "P2MW.S_ModularCurve_minpoly_jqN_map_eq_prod_slots.ModularCurve"

namespace ModularCurve
p2m_export "ModularCurve" "qExpand qExpand_coeff_mul qExpand_coeff_of_not_dvd qExpand_one_apply qExpand_congr qExpand_qExpand jq coeff_jq_neg_one coeff_jq_of_lt jqN dedekindPsi dedekindPsi_one evalAtJ_X ModularPolynomialData modularFunctionField jq_mem jGen modularFunctionFieldFull jqd_mem_full modularFunctionField_le_full coeffEmb coeffEmb_coeff qTwist qTwist_coeff qTwist_one_apply qTwist_qTwist qTwist_qExpand EvalSymm coeffMap_qExpand PhiGen.splits_prime_at_slot exists_phiIrreducible_evalSymm finrank_adjoin_jqN_eq_of_prime dedekindPsi_prime_pow dedekindPsi_mul_of_coprime functionFieldGeneration_of_squarefree functionFieldGeneration_iff_full_eq"
namespace W1
p2m_open "ModularCurve~dedekindPsi_prime~coeffEmb_qExpand~jqN_prime_not_mem_adjoin"

variable {K : Type*} [Field K] [Algebra ℚ K]

omit [Algebra ℚ K] in

theorem isPrimitiveRoot_pow_div {N : ℕ} [NeZero N] {ζ : Kˣ} (hζ : IsPrimitiveRoot (ζ : K) N)
    {p : ℕ} (hpN : p ∣ N) : IsPrimitiveRoot ((ζ ^ (N / p) : Kˣ) : K) p := by
  have hN : N ≠ 0 := NeZero.ne N
  have hd0 : N / p ≠ 0 := by
    intro h0
    have hc := Nat.div_mul_cancel hpN
    rw [h0, zero_mul] at hc
    exact hN hc.symm
  have h := hζ.pow_of_dvd hd0 (Nat.div_dvd_of_dvd hpN)
  rw [Nat.div_div_self hpN hN] at h
  rwa [← Units.val_pow_eq_pow_val] at h

theorem qExpand_qTwist_TS (e : ℕ) [NeZero e] (u : Kˣ) (m : ℕ) [NeZero m] (w : Kˣ) :
    qExpand K e (qTwist u (TS K m w)) = TS K (e * m) (u ^ (m : ℤ) * w) := by
  rw [qTwist_TS, qExpand_TS]

end ModularCurve.W1
p2m_reactivate "P2MW.S_ModularCurve_minpoly_jqN_map_eq_prod_slots.ModularCurve P2MW.S_ModularCurve_minpoly_jqN_map_eq_prod_slots.ModularCurve.W1"
p2m_reactivate "P2MW.S_ModularCurve_minpoly_jqN_map_eq_prod_slots.ModularCurve P2MW.S_ModularCurve_minpoly_jqN_map_eq_prod_slots.ModularCurve.W1"

namespace ModularCurve
p2m_export "ModularCurve" "qExpand qExpand_coeff_mul qExpand_coeff_of_not_dvd qExpand_one_apply qExpand_congr qExpand_qExpand jq coeff_jq_neg_one coeff_jq_of_lt jqN dedekindPsi dedekindPsi_one evalAtJ_X ModularPolynomialData modularFunctionField jq_mem jGen modularFunctionFieldFull jqd_mem_full modularFunctionField_le_full coeffEmb coeffEmb_coeff qTwist qTwist_coeff qTwist_one_apply qTwist_qTwist qTwist_qExpand EvalSymm coeffMap_qExpand PhiGen.splits_prime_at_slot exists_phiIrreducible_evalSymm finrank_adjoin_jqN_eq_of_prime dedekindPsi_prime_pow dedekindPsi_mul_of_coprime functionFieldGeneration_of_squarefree functionFieldGeneration_iff_full_eq"
namespace W1
p2m_open "ModularCurve~dedekindPsi_prime~coeffEmb_qExpand~jqN_prime_not_mem_adjoin"

variable {K : Type*} [Field K] [Algebra ℚ K]

private theorem prod_form_ne_zero (N : ℕ) (ζ : Kˣ) (p : ℕ) [NeZero p] (e : ℕ) [NeZero e]
    (u : Kˣ) :
    (Polynomial.X - Polynomial.C (qExpand K (p * (p * e)) (qTwist (u ^ (p * p)) (coeffEmb K jq)))) *
        ∏ b ∈ Finset.range p,
          (Polynomial.X - Polynomial.C (qExpand K e (qTwist (u * ζ ^ (b * (N / p))) (coeffEmb K jq)))) ≠ 0 :=
  mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
    (Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _).ne_zero

theorem roots_prime_at_slot (N : ℕ) [NeZero N] (ζ : Kˣ) (hζ : IsPrimitiveRoot (ζ : K) N)
    (p : ℕ) [hp : Fact (Nat.Prime p)] (hpN : p ∣ N) (data : ModularPolynomialData p)
    (e : ℕ) [NeZero e] (u : Kˣ) :
    (data.Φ.map (Polynomial.eval₂RingHom (Int.castRingHom (LaurentSeries K))
        (qExpand K (p * e) (qTwist (u ^ p) (coeffEmb K jq))))).roots
      = (qExpand K (p * (p * e)) (qTwist (u ^ (p * p)) (coeffEmb K jq))) ::ₘ
          (Multiset.range p).map
            (fun b => qExpand K e (qTwist (u * ζ ^ (b * (N / p))) (coeffEmb K jq))) := by
  rw [ModularCurve.PhiGen.splits_prime_at_slot N ζ hζ p hpN data e u,
    Polynomial.roots_mul (prod_form_ne_zero N ζ p e u), Polynomial.roots_X_sub_C,
    Finset.prod_eq_multiset_prod, Finset.range_val,
    show (Multiset.range p).map
          (fun b => Polynomial.X - Polynomial.C (qExpand K e (qTwist (u * ζ ^ (b * (N / p))) (coeffEmb K jq))))
        = ((Multiset.range p).map
            (fun b => qExpand K e (qTwist (u * ζ ^ (b * (N / p))) (coeffEmb K jq)))).map
            (fun a => Polynomial.X - Polynomial.C a) from
      (Multiset.map_map (fun a => Polynomial.X - Polynomial.C a)
        (fun b => qExpand K e (qTwist (u * ζ ^ (b * (N / p))) (coeffEmb K jq)))
        (Multiset.range p)).symm,
    Polynomial.roots_multiset_prod_X_sub_C, Multiset.singleton_add]

theorem roots_prime_at_slot_nodup (N : ℕ) [NeZero N] (ζ : Kˣ) (hζ : IsPrimitiveRoot (ζ : K) N)
    (p : ℕ) [hp : Fact (Nat.Prime p)] (hpN : p ∣ N) (e : ℕ) [NeZero e] (u : Kˣ) :
    ((qExpand K (p * (p * e)) (qTwist (u ^ (p * p)) (coeffEmb K jq))) ::ₘ
        (Multiset.range p).map
          (fun b => qExpand K e (qTwist (u * ζ ^ (b * (N / p))) (coeffEmb K jq)))).Nodup := by
  have hζp : IsPrimitiveRoot ((ζ ^ (N / p) : Kˣ) : K) p := isPrimitiveRoot_pow_div hζ hpN
  rw [Multiset.nodup_cons]
  constructor
  ·
    intro hmem
    obtain ⟨b, hb, heq⟩ := Multiset.mem_map.mp hmem
    have h := (TS_injective (K := K) (e := e) (e' := p * (p * e))
      (u := u * ζ ^ (b * (N / p))) (u' := u ^ (p * p)) heq).1
    have hp2 : 2 ≤ p := hp.out.two_le
    have he1 : 0 < e := Nat.pos_of_ne_zero (NeZero.ne e)
    have hmono : 2 * (2 * e) ≤ p * (p * e) := Nat.mul_le_mul hp2 (Nat.mul_le_mul hp2 le_rfl)
    rw [← h] at hmono
    omega
  ·
    refine Multiset.Nodup.map_on ?_ (Multiset.nodup_range p)
    intro b hb b' hb' heq
    rw [Multiset.mem_range] at hb hb'
    have h := (TS_injective (K := K) (e := e) (e' := e)
      (u := u * ζ ^ (b * (N / p))) (u' := u * ζ ^ (b' * (N / p))) heq).2
    have h2 : ζ ^ (b * (N / p)) = ζ ^ (b' * (N / p)) := mul_left_cancel h
    have h3 : (ζ ^ (N / p)) ^ b = (ζ ^ (N / p)) ^ b' := by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm (N / p) b, Nat.mul_comm (N / p) b']
      exact h2
    have h4 : ((ζ ^ (N / p) : Kˣ) : K) ^ b = ((ζ ^ (N / p) : Kˣ) : K) ^ b' := by
      rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, h3]
    exact hζp.pow_inj hb hb' h4

theorem roots_prime_at_slot_roots_nodup (N : ℕ) [NeZero N] (ζ : Kˣ)
    (hζ : IsPrimitiveRoot (ζ : K) N) (p : ℕ) [hp : Fact (Nat.Prime p)] (hpN : p ∣ N)
    (data : ModularPolynomialData p) (e : ℕ) [NeZero e] (u : Kˣ) :
    (data.Φ.map (Polynomial.eval₂RingHom (Int.castRingHom (LaurentSeries K))
        (qExpand K (p * e) (qTwist (u ^ p) (coeffEmb K jq))))).roots.Nodup := by
  rw [roots_prime_at_slot N ζ hζ p hpN data e u]
  exact roots_prime_at_slot_nodup N ζ hζ p hpN e u

theorem isRoot_prime_at_slot_iff (N : ℕ) [NeZero N] (ζ : Kˣ) (hζ : IsPrimitiveRoot (ζ : K) N)
    (p : ℕ) [hp : Fact (Nat.Prime p)] (hpN : p ∣ N) (data : ModularPolynomialData p)
    (e : ℕ) [NeZero e] (u : Kˣ) (y : LaurentSeries K) :
    (data.Φ.map (Polynomial.eval₂RingHom (Int.castRingHom (LaurentSeries K))
        (qExpand K (p * e) (qTwist (u ^ p) (coeffEmb K jq))))).IsRoot y ↔
      y = qExpand K (p * (p * e)) (qTwist (u ^ (p * p)) (coeffEmb K jq)) ∨
        ∃ b < p, y = qExpand K e (qTwist (u * ζ ^ (b * (N / p))) (coeffEmb K jq)) := by
  have hne : data.Φ.map (Polynomial.eval₂RingHom (Int.castRingHom (LaurentSeries K))
      (qExpand K (p * e) (qTwist (u ^ p) (coeffEmb K jq)))) ≠ 0 := by
    rw [ModularCurve.PhiGen.splits_prime_at_slot N ζ hζ p hpN data e u]
    exact prod_form_ne_zero N ζ p e u
  rw [← Polynomial.mem_roots hne, roots_prime_at_slot N ζ hζ p hpN data e u,
    Multiset.mem_cons, Multiset.mem_map]
  constructor
  · rintro (h | ⟨b, hb, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨b, Multiset.mem_range.mp hb, rfl⟩
  · rintro (h | ⟨b, hb, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨b, Multiset.mem_range.mpr hb, rfl⟩

end ModularCurve.W1
p2m_reactivate "P2MW.S_ModularCurve_minpoly_jqN_map_eq_prod_slots.ModularCurve P2MW.S_ModularCurve_minpoly_jqN_map_eq_prod_slots.ModularCurve.W1"
p2m_reactivate "P2MW.S_ModularCurve_minpoly_jqN_map_eq_prod_slots.ModularCurve P2MW.S_ModularCurve_minpoly_jqN_map_eq_prod_slots.ModularCurve.W1"

namespace ModularCurve
p2m_export "ModularCurve" "qExpand qExpand_coeff_mul qExpand_coeff_of_not_dvd qExpand_one_apply qExpand_congr qExpand_qExpand jq coeff_jq_neg_one coeff_jq_of_lt jqN dedekindPsi dedekindPsi_one evalAtJ_X ModularPolynomialData modularFunctionField jq_mem jGen modularFunctionFieldFull jqd_mem_full modularFunctionField_le_full coeffEmb coeffEmb_coeff qTwist qTwist_coeff qTwist_one_apply qTwist_qTwist qTwist_qExpand EvalSymm coeffMap_qExpand PhiGen.splits_prime_at_slot exists_phiIrreducible_evalSymm finrank_adjoin_jqN_eq_of_prime dedekindPsi_prime_pow dedekindPsi_mul_of_coprime functionFieldGeneration_of_squarefree functionFieldGeneration_iff_full_eq"
namespace W1
p2m_open "ModularCurve~dedekindPsi_prime~coeffEmb_qExpand~jqN_prime_not_mem_adjoin"

def phiAtSeed {R : Type*} [CommRing R] {n : ℕ} [NeZero n] (data : ModularPolynomialData n) (x : R) :
    Polynomial R :=
  data.Φ.map (Polynomial.eval₂RingHom (Int.castRingHom R) x)

theorem phiAtSeed_map {R S : Type*} [CommRing R] [CommRing S] {n : ℕ} [NeZero n]
    (data : ModularPolynomialData n) (x : R) (f : R →+* S) :
    (phiAtSeed data x).map f = phiAtSeed data (f x) := by
  rw [phiAtSeed, phiAtSeed, Polynomial.map_map]
  congr 1
  refine Polynomial.ringHom_ext' ?_ ?_
  · exact RingHom.ext_int _ _
  · simp

theorem phiAtSeed_monic {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ} [NeZero n]
    (data : ModularPolynomialData n) (x : R) : (phiAtSeed data x).Monic :=
  data.monic.map _

theorem phiAtSeed_natDegree {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ} [NeZero n]
    (data : ModularPolynomialData n) (x : R) : (phiAtSeed data x).natDegree = dedekindPsi n := by
  rw [phiAtSeed, data.monic.natDegree_map, data.natDegree_eq]

theorem phiAtSeed_jq_eval (n : ℕ) [NeZero n] (data : ModularPolynomialData n) :
    (phiAtSeed data jq).eval (jqN n) = 0 := by
  have h := data.eval_eq_zero
  rw [phiAtSeed, Polynomial.eval_map]
  convert h using 2 <;> try rfl
  refine Polynomial.ringHom_ext' ?_ ?_
  · exact RingHom.ext_int _ _
  · simp [evalAtJ_X]

theorem phiAtSeed_eval_map {R S : Type*} [CommRing R] [CommRing S] {n : ℕ} [NeZero n]
    (data : ModularPolynomialData n) (x y : R) (f : R →+* S) (h : (phiAtSeed data x).eval y = 0) :
    (phiAtSeed data (f x)).eval (f y) = 0 := by
  rw [← phiAtSeed_map, Polynomial.eval_map, Polynomial.eval₂_hom, h, map_zero]

theorem phiAtSeed_jqN_eval (n : ℕ) [NeZero n] (data : ModularPolynomialData n) (M : ℕ) [NeZero M] :
    (phiAtSeed data (jqN M)).eval (jqN (M * n)) = 0 := by
  have h := phiAtSeed_eval_map data jq (jqN n) (qExpand ℚ M) (phiAtSeed_jq_eval n data)
  rwa [jqN, qExpand_qExpand] at h

theorem phiAtSeed_iota_eval {K : Type*} [Field K] [Algebra ℚ K] (A : ℕ) [NeZero A] (n : ℕ) [NeZero n]
    (data : ModularPolynomialData n) (M : ℕ) [NeZero M] :
    (phiAtSeed data (coeffEmb K (qExpand ℚ A (jqN M)))).eval (coeffEmb K (qExpand ℚ A (jqN (M * n)))) = 0 :=
  phiAtSeed_eval_map data _ _ ((coeffEmb K).comp (qExpand ℚ A)) (phiAtSeed_jqN_eval n data M)

end ModularCurve.W1
p2m_reactivate "P2MW.S_ModularCurve_minpoly_jqN_map_eq_prod_slots.ModularCurve P2MW.S_ModularCurve_minpoly_jqN_map_eq_prod_slots.ModularCurve.W1"
p2m_reactivate "P2MW.S_ModularCurve_minpoly_jqN_map_eq_prod_slots.ModularCurve P2MW.S_ModularCurve_minpoly_jqN_map_eq_prod_slots.ModularCurve.W1"

namespace ModularCurve
p2m_export "ModularCurve" "qExpand qExpand_coeff_mul qExpand_coeff_of_not_dvd qExpand_one_apply qExpand_congr qExpand_qExpand jq coeff_jq_neg_one coeff_jq_of_lt jqN dedekindPsi dedekindPsi_one evalAtJ_X ModularPolynomialData modularFunctionField jq_mem jGen modularFunctionFieldFull jqd_mem_full modularFunctionField_le_full coeffEmb coeffEmb_coeff qTwist qTwist_coeff qTwist_one_apply qTwist_qTwist qTwist_qExpand EvalSymm coeffMap_qExpand PhiGen.splits_prime_at_slot exists_phiIrreducible_evalSymm finrank_adjoin_jqN_eq_of_prime dedekindPsi_prime_pow dedekindPsi_mul_of_coprime functionFieldGeneration_of_squarefree functionFieldGeneration_iff_full_eq"
namespace W1
p2m_open "ModularCurve~dedekindPsi_prime~coeffEmb_qExpand~jqN_prime_not_mem_adjoin"

def slotAt (n d : ℕ) : ℕ :=
  ((Finset.range d).filter fun b => Nat.gcd (Nat.gcd (n / d) b) d = 1).card

private def slots (n : ℕ) : ℕ := ∑ d ∈ n.divisors, slotAt n d

private theorem slotCond_eq (x d b : ℕ) :
    Nat.gcd (Nat.gcd x b) d = Nat.gcd (Nat.gcd x d) b := by
  rw [Nat.gcd_assoc, Nat.gcd_comm b d, ← Nat.gcd_assoc]

private theorem slotCond_iff (x d b : ℕ) :
    Nat.gcd (Nat.gcd x b) d = 1 ↔ Nat.Coprime (Nat.gcd x d) b := by
  rw [slotCond_eq]

private theorem gcd_eq_of_modEq {a b n : ℕ} (h : a ≡ b [MOD n]) :
    Nat.gcd n a = Nat.gcd n b := by
  have h' : a % n = b % n := h
  rw [Nat.gcd_rec n a, Nat.gcd_rec n b, h']

private theorem slotCond_mod_iff (x d b : ℕ) :
    Nat.Coprime (Nat.gcd x d) (b % d) ↔ Nat.Coprime (Nat.gcd x d) b := by
  unfold Nat.Coprime
  rw [gcd_eq_of_modEq ((Nat.mod_modEq b d).of_dvd (Nat.gcd_dvd_right x d))]

private theorem slotAt_one (n : ℕ) : slotAt n 1 = 1 := by
  unfold slotAt
  simp [Nat.gcd_one_right]

private theorem slotAt_self (n : ℕ) (hn : 0 < n) : slotAt n n = n := by
  unfold slotAt
  simp [Nat.div_self hn, Nat.gcd_one_left]

private theorem slotAt_prime_pow_mid {p : ℕ} (hp : p.Prime) {i k : ℕ} (hi0 : 0 < i)
    (hik : i < k) : slotAt (p ^ k) (p ^ i) = Nat.totient (p ^ i) := by
  unfold slotAt
  rw [Nat.totient_eq_card_coprime]
  congr 1
  refine Finset.filter_congr fun b _ => ?_
  rw [slotCond_iff]
  constructor
  · intro h
    have hpg : p ∣ Nat.gcd (p ^ k / p ^ i) (p ^ i) := by
      refine Nat.dvd_gcd ?_ (dvd_pow_self p hi0.ne')
      rw [Nat.pow_div hik.le hp.pos]
      exact dvd_pow_self p (by omega)
    exact Nat.Coprime.pow_left i (Nat.Coprime.coprime_dvd_left hpg h)
  · intro h
    exact Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_right _ _) h

private theorem slots_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    slots (p ^ (k + 1)) = p ^ (k + 1) + p ^ k := by
  unfold slots
  rw [Nat.sum_divisors_prime_pow hp, Finset.sum_range_succ]
  have hrest : ∀ x ∈ Finset.range (k + 1),
      slotAt (p ^ (k + 1)) (p ^ x) = Nat.totient (p ^ x) := by
    intro x hx
    rcases Nat.eq_zero_or_pos x with rfl | hx0
    · rw [pow_zero, slotAt_one, Nat.totient_one]
    · exact slotAt_prime_pow_mid hp hx0 (Finset.mem_range.mp hx)
  rw [Finset.sum_congr rfl hrest, slotAt_self _ (pow_pos hp.pos _),
    ← Nat.sum_divisors_prime_pow (f := Nat.totient) hp, Nat.sum_totient, Nat.add_comm]

private theorem dedekindPsi_prime_pow' {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ModularCurve.dedekindPsi (p ^ (k + 1)) = p ^ (k + 1) + p ^ k := by
  unfold ModularCurve.dedekindPsi
  have hfil : Finset.filter (fun d => Squarefree d) (p ^ (k + 1)).divisors = {1, p} := by
    ext x
    simp only [Finset.mem_filter, Nat.mem_divisors_prime_pow hp, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨j, -, rfl⟩, hsq⟩
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · exact Or.inl (pow_zero p)
      · have hj1 : j = 1 := ((Nat.squarefree_pow_iff hp.ne_one hj0.ne').mp hsq).2
        subst hj1
        exact Or.inr (pow_one p)
    · rintro (rfl | rfl)
      · exact ⟨⟨0, Nat.zero_le _, (pow_zero p).symm⟩, squarefree_one⟩
      · exact ⟨⟨1, by omega, (pow_one _).symm⟩, hp.prime.squarefree⟩
  rw [hfil, Finset.sum_pair hp.one_lt.ne, Nat.div_one, pow_succ,
    Nat.mul_div_cancel _ hp.pos]

private theorem slotAt_mul (M M' d₁ d₂ : ℕ) (hM : M ≠ 0) (hM' : M' ≠ 0)
    (hco : Nat.Coprime M M') (hd₁ : d₁ ∣ M) (hd₂ : d₂ ∣ M') :
    slotAt (M * M') (d₁ * d₂) = slotAt M d₁ * slotAt M' d₂ := by
  have hd₁0 : 0 < d₁ :=
    Nat.pos_of_ne_zero (by rintro rfl; exact hM (Nat.eq_zero_of_zero_dvd hd₁))
  have hd₂0 : 0 < d₂ :=
    Nat.pos_of_ne_zero (by rintro rfl; exact hM' (Nat.eq_zero_of_zero_dvd hd₂))
  have hcod : Nat.Coprime d₁ d₂ :=
    Nat.Coprime.coprime_dvd_left hd₁ (Nat.Coprime.coprime_dvd_right hd₂ hco)
  have hxM : M / d₁ ∣ M := ⟨d₁, (Nat.div_mul_cancel hd₁).symm⟩
  have hyM' : M' / d₂ ∣ M' := ⟨d₂, (Nat.div_mul_cancel hd₂).symm⟩
  have hxy : (M * M') / (d₁ * d₂) = (M / d₁) * (M' / d₂) :=
    (Nat.div_mul_div_comm hd₁ hd₂).symm
  have hyd₁ : Nat.Coprime (M' / d₂) d₁ :=
    Nat.Coprime.coprime_dvd_left hyM' (Nat.Coprime.coprime_dvd_right hd₁ hco.symm)
  have hxd₂ : Nat.Coprime (M / d₁) d₂ :=
    Nat.Coprime.coprime_dvd_left hxM (Nat.Coprime.coprime_dvd_right hd₂ hco)
  have hg₁g : Nat.gcd (M / d₁) d₁ ∣ Nat.gcd ((M * M') / (d₁ * d₂)) (d₁ * d₂) := by
    rw [hxy]
    exact Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).mul_right _) ((Nat.gcd_dvd_right _ _).mul_right _)
  have hg₂g : Nat.gcd (M' / d₂) d₂ ∣ Nat.gcd ((M * M') / (d₁ * d₂)) (d₁ * d₂) := by
    rw [hxy]
    exact Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).mul_left _) ((Nat.gcd_dvd_right _ _).mul_left _)
  have hgg : Nat.gcd ((M * M') / (d₁ * d₂)) (d₁ * d₂) ∣
      Nat.gcd (M / d₁) d₁ * Nat.gcd (M' / d₂) d₂ := by
    have hgdd : Nat.gcd ((M * M') / (d₁ * d₂)) (d₁ * d₂) ∣ d₁ * d₂ := Nat.gcd_dvd_right _ _
    have hgxy : Nat.gcd ((M * M') / (d₁ * d₂)) (d₁ * d₂) ∣ (M / d₁) * (M' / d₂) := by
      rw [← hxy]
      exact Nat.gcd_dvd_left _ _
    have hgyx : Nat.gcd ((M * M') / (d₁ * d₂)) (d₁ * d₂) ∣ (M' / d₂) * (M / d₁) :=
      hgxy.trans (dvd_of_eq (Nat.mul_comm (M / d₁) (M' / d₂)))
    have hsplit : Nat.gcd (Nat.gcd ((M * M') / (d₁ * d₂)) (d₁ * d₂)) d₁ *
        Nat.gcd (Nat.gcd ((M * M') / (d₁ * d₂)) (d₁ * d₂)) d₂ =
        Nat.gcd ((M * M') / (d₁ * d₂)) (d₁ * d₂) :=
      (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hcod).mpr hgdd
    rw [← hsplit]
    refine Nat.mul_dvd_mul ?_ ?_
    · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ d₁)
      have h2 : Nat.Coprime (Nat.gcd (Nat.gcd ((M * M') / (d₁ * d₂)) (d₁ * d₂)) d₁)
          (M' / d₂) := Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_right _ d₁) hyd₁.symm
      exact h2.dvd_of_dvd_mul_right ((Nat.gcd_dvd_left _ d₁).trans hgxy)
    · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ d₂)
      have h2 : Nat.Coprime (Nat.gcd (Nat.gcd ((M * M') / (d₁ * d₂)) (d₁ * d₂)) d₂)
          (M / d₁) := Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_right _ d₂) hxd₂.symm
      exact h2.dvd_of_dvd_mul_right ((Nat.gcd_dvd_left _ d₂).trans hgyx)
  have hfwd : ∀ b : ℕ, Nat.gcd (Nat.gcd ((M * M') / (d₁ * d₂)) b) (d₁ * d₂) = 1 →
      Nat.gcd (Nat.gcd (M / d₁) (b % d₁)) d₁ = 1 ∧
        Nat.gcd (Nat.gcd (M' / d₂) (b % d₂)) d₂ = 1 := by
    intro b hb
    rw [slotCond_iff] at hb
    constructor
    · rw [slotCond_iff, slotCond_mod_iff]
      exact Nat.Coprime.coprime_dvd_left hg₁g hb
    · rw [slotCond_iff, slotCond_mod_iff]
      exact Nat.Coprime.coprime_dvd_left hg₂g hb
  have hbwd : ∀ b₁ b₂ k : ℕ, Nat.gcd (Nat.gcd (M / d₁) b₁) d₁ = 1 →
      Nat.gcd (Nat.gcd (M' / d₂) b₂) d₂ = 1 → k ≡ b₁ [MOD d₁] → k ≡ b₂ [MOD d₂] →
      Nat.gcd (Nat.gcd ((M * M') / (d₁ * d₂)) k) (d₁ * d₂) = 1 := by
    intro b₁ b₂ k h₁ h₂ hk₁ hk₂
    rw [slotCond_iff] at h₁ h₂ ⊢
    have hc₁ : Nat.Coprime (Nat.gcd (M / d₁) d₁) k := by
      unfold Nat.Coprime
      rw [gcd_eq_of_modEq (hk₁.of_dvd (Nat.gcd_dvd_right (M / d₁) d₁))]
      exact h₁
    have hc₂ : Nat.Coprime (Nat.gcd (M' / d₂) d₂) k := by
      unfold Nat.Coprime
      rw [gcd_eq_of_modEq (hk₂.of_dvd (Nat.gcd_dvd_right (M' / d₂) d₂))]
      exact h₂
    exact Nat.Coprime.coprime_dvd_left hgg (Nat.coprime_mul_iff_left.mpr ⟨hc₁, hc₂⟩)
  unfold slotAt
  rw [← Finset.card_product]
  refine Finset.card_bij' (fun b _ => (b % d₁, b % d₂))
    (fun q _ => (Nat.chineseRemainder hcod q.1 q.2 : ℕ)) ?_ ?_ ?_ ?_
  · intro b hb
    obtain ⟨hbr, hbc⟩ := Finset.mem_filter.mp hb
    obtain ⟨h₁, h₂⟩ := hfwd b hbc
    exact Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt b hd₁0), h₁⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt b hd₂0), h₂⟩⟩
  · intro q hq
    obtain ⟨hq₁, hq₂⟩ := Finset.mem_product.mp hq
    have hcrt := (Nat.chineseRemainder hcod q.1 q.2).prop
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (Nat.chineseRemainder_lt_mul hcod q.1 q.2 hd₁0.ne' hd₂0.ne'), ?_⟩
    exact hbwd q.1 q.2 _ (Finset.mem_filter.mp hq₁).2 (Finset.mem_filter.mp hq₂).2
      hcrt.1 hcrt.2
  · intro b hb
    have hb' : b < d₁ * d₂ := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
    have hcrt := (Nat.chineseRemainder hcod (b % d₁) (b % d₂)).prop
    have h₁ : (Nat.chineseRemainder hcod (b % d₁) (b % d₂) : ℕ) ≡ b [MOD d₁] :=
      hcrt.1.trans (Nat.mod_modEq b d₁)
    have h₂ : (Nat.chineseRemainder hcod (b % d₁) (b % d₂) : ℕ) ≡ b [MOD d₂] :=
      hcrt.2.trans (Nat.mod_modEq b d₂)
    exact ((Nat.modEq_and_modEq_iff_modEq_mul hcod).mp ⟨h₁, h₂⟩).eq_of_lt_of_lt
      (Nat.chineseRemainder_lt_mul hcod _ _ hd₁0.ne' hd₂0.ne') hb'
  · intro q hq
    obtain ⟨hq₁, hq₂⟩ := Finset.mem_product.mp hq
    have hb₁ : q.1 < d₁ := Finset.mem_range.mp (Finset.mem_filter.mp hq₁).1
    have hb₂ : q.2 < d₂ := Finset.mem_range.mp (Finset.mem_filter.mp hq₂).1
    have hcrt := (Nat.chineseRemainder hcod q.1 q.2).prop
    have h₁ : (Nat.chineseRemainder hcod q.1 q.2 : ℕ) % d₁ = q.1 := by
      have h' : (Nat.chineseRemainder hcod q.1 q.2 : ℕ) % d₁ = q.1 % d₁ := hcrt.1
      rw [h', Nat.mod_eq_of_lt hb₁]
    have h₂ : (Nat.chineseRemainder hcod q.1 q.2 : ℕ) % d₂ = q.2 := by
      have h' : (Nat.chineseRemainder hcod q.1 q.2 : ℕ) % d₂ = q.2 % d₂ := hcrt.2
      rw [h', Nat.mod_eq_of_lt hb₂]
    exact Prod.ext h₁ h₂

private theorem gcd_mul_left_of_dvd (M M' : ℕ) (hco : Nat.Coprime M M') {e₁ e₂ : ℕ}
    (he₁ : e₁ ∣ M) (he₂ : e₂ ∣ M') : Nat.gcd (e₁ * e₂) M = e₁ := by
  refine Nat.dvd_antisymm ?_ (Nat.dvd_gcd (dvd_mul_right e₁ e₂) he₁)
  have hc : Nat.Coprime (Nat.gcd (e₁ * e₂) M) e₂ :=
    Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_right _ _)
      (Nat.Coprime.coprime_dvd_right he₂ hco)
  exact hc.dvd_of_dvd_mul_right (Nat.gcd_dvd_left _ _)

private theorem gcd_mul_right_of_dvd (M M' : ℕ) (hco : Nat.Coprime M M') {e₁ e₂ : ℕ}
    (he₁ : e₁ ∣ M) (he₂ : e₂ ∣ M') : Nat.gcd (e₁ * e₂) M' = e₂ := by
  refine Nat.dvd_antisymm ?_ (Nat.dvd_gcd (dvd_mul_left e₂ e₁) he₂)
  have hc : Nat.Coprime (Nat.gcd (e₁ * e₂) M') e₁ :=
    Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_right _ _)
      (Nat.Coprime.coprime_dvd_right he₁ hco.symm)
  have h1 : Nat.gcd (e₁ * e₂) M' ∣ e₂ * e₁ :=
    (Nat.gcd_dvd_left (e₁ * e₂) M').trans (dvd_of_eq (Nat.mul_comm e₁ e₂))
  exact hc.dvd_of_dvd_mul_right h1

private theorem slots_mul (M M' : ℕ) (hM : M ≠ 0) (hM' : M' ≠ 0)
    (hco : Nat.Coprime M M') : slots (M * M') = slots M * slots M' := by
  unfold slots
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_bij' (fun d _ => (Nat.gcd d M, Nat.gcd d M')) (fun q _ => q.1 * q.2)
    ?_ ?_ ?_ ?_ ?_
  · intro d hd
    exact Finset.mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d M, hM⟩,
        Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d M', hM'⟩⟩
  · intro q hq
    obtain ⟨hq₁, hq₂⟩ := Finset.mem_product.mp hq
    exact Nat.mem_divisors.mpr
      ⟨Nat.mul_dvd_mul (Nat.mem_divisors.mp hq₁).1 (Nat.mem_divisors.mp hq₂).1,
        Nat.mul_ne_zero hM hM'⟩
  · intro d hd
    exact (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hco).mpr (Nat.mem_divisors.mp hd).1
  · intro q hq
    obtain ⟨hq₁, hq₂⟩ := Finset.mem_product.mp hq
    exact Prod.ext
      (gcd_mul_left_of_dvd M M' hco (Nat.mem_divisors.mp hq₁).1 (Nat.mem_divisors.mp hq₂).1)
      (gcd_mul_right_of_dvd M M' hco (Nat.mem_divisors.mp hq₁).1 (Nat.mem_divisors.mp hq₂).1)
  · intro d hd
    have hsplit : Nat.gcd d M * Nat.gcd d M' = d :=
      (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hco).mpr (Nat.mem_divisors.mp hd).1
    conv_lhs => rw [← hsplit]
    exact slotAt_mul M M' (Nat.gcd d M) (Nat.gcd d M') hM hM' hco
      (Nat.gcd_dvd_right d M) (Nat.gcd_dvd_right d M')

theorem slots_eq_dedekindPsi : ∀ n : ℕ, n ≠ 0 → slots n = ModularCurve.dedekindPsi n := by
  intro n
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    intro _
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [slots_prime_pow hp j, dedekindPsi_prime_pow' hp j]
  | zero => exact fun h0 => absurd rfl h0
  | one =>
    intro _
    rw [ModularCurve.dedekindPsi_one]
    unfold slots
    rw [Nat.divisors_one, Finset.sum_singleton]
    exact slotAt_one 1
  | coprime a b ha hb hab iha ihb =>
    intro _
    rw [slots_mul a b (by omega) (by omega) hab, iha (by omega), ihb (by omega),
      ModularCurve.dedekindPsi_mul_of_coprime a b hab]

theorem dedekindPsi_pos {n : ℕ} (hn : n ≠ 0) : 0 < ModularCurve.dedekindPsi n := by
  have h1 : (1 : ℕ) ∈ n.divisors.filter (fun d => Squarefree d) :=
    Finset.mem_filter.mpr ⟨Nat.one_mem_divisors.mpr hn, squarefree_one⟩
  have h2 : n / 1 ≤ ∑ d ∈ n.divisors with Squarefree d, n / d :=
    Finset.single_le_sum (f := fun d => n / d) (fun i _ => Nat.zero_le _) h1
  rw [Nat.div_one] at h2
  exact lt_of_lt_of_le (Nat.pos_of_ne_zero hn) h2

theorem dedekindPsi_prime (p : ℕ) (hp : p.Prime) :
    ModularCurve.dedekindPsi p = p + 1 := by
  have h1 := ModularCurve.dedekindPsi_prime_pow p 1 hp one_ne_zero
  rw [pow_one] at h1
  rw [h1]
  norm_num

theorem dedekindPsi_mul_prime_not_dvd {m p : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m) :
    ModularCurve.dedekindPsi (m * p) = ModularCurve.dedekindPsi m * (p + 1) := by
  have hco : Nat.Coprime m p := ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpm).symm
  rw [ModularCurve.dedekindPsi_mul_of_coprime m p hco, dedekindPsi_prime p hp]

theorem dedekindPsi_mul_prime_dvd {m p : ℕ} (hm : m ≠ 0) (hp : p.Prime)
    (hpm : p ∣ m) : ModularCurve.dedekindPsi (m * p) = ModularCurve.dedekindPsi m * p := by
  obtain ⟨k, u, hpu, hmu⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm p hp.ne_one
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := by
    rcases k with - | k'
    · exfalso
      rw [hmu, pow_zero, one_mul] at hpm
      exact hpu hpm
    · exact ⟨k', rfl⟩
  subst hmu
  have hcou : ∀ j : ℕ, j ≠ 0 → Nat.Coprime (p ^ j) u :=
    fun j _ => Nat.Coprime.pow_left j ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpu)
  have h1 : p ^ (k' + 1) * u * p = p ^ (k' + 2) * u := by ring
  rw [h1, ModularCurve.dedekindPsi_mul_of_coprime _ u (hcou _ (Nat.succ_ne_zero _)),
    ModularCurve.dedekindPsi_mul_of_coprime _ u (hcou _ (Nat.succ_ne_zero _)),
    ModularCurve.dedekindPsi_prime_pow p (k' + 2) hp (Nat.succ_ne_zero _),
    ModularCurve.dedekindPsi_prime_pow p (k' + 1) hp (Nat.succ_ne_zero _)]
  have h2 : k' + 2 - 1 = k' + 1 := rfl
  have h3 : k' + 1 - 1 = k' := rfl
  rw [h2, h3]
  ring

variable {K : Type*} [Field K] [Algebra ℚ K]

def sv (K : Type*) [Field K] [Algebra ℚ K] (ζ : Kˣ) (a b : ℕ) : LaurentSeries K :=
  if h : a = 0 then 0 else
    letI : NeZero a := ⟨h⟩
    qExpand K (a * a) (qTwist (ζ ^ (b * a)) (coeffEmb K jq))

theorem sv_eq (ζ : Kˣ) (a b : ℕ) [NeZero a] :
    sv K ζ a b = qExpand K (a * a) (qTwist (ζ ^ (b * a)) (coeffEmb K jq)) := by
  unfold sv
  rw [dif_neg (NeZero.ne a)]

theorem sv_eq_TS (ζ : Kˣ) (a b : ℕ) [NeZero a] :
    sv K ζ a b = TS K (a * a) (ζ ^ (b * a)) :=
  sv_eq ζ a b

theorem TS_congr' {e e' : ℕ} [NeZero e] [NeZero e'] {u u' : Kˣ} (he : e = e')
    (hu : u = u') : TS K e u = TS K e' u' := by
  subst he
  rw [hu]

theorem sv_inj {M : ℕ} {ζ : Kˣ} (hζ : IsPrimitiveRoot (ζ : K) M)
    {a b a' b' : ℕ} (ha0 : a ≠ 0) (ha0' : a' ≠ 0) (hb : b * a < M) (hb' : b' * a' < M)
    (h : sv K ζ a b = sv K ζ a' b') : a = a' ∧ b = b' := by
  haveI : NeZero a := ⟨ha0⟩
  haveI : NeZero a' := ⟨ha0'⟩
  rw [sv_eq_TS, sv_eq_TS] at h
  obtain ⟨he, hu⟩ := TS_injective h
  have haa : a = a' := (mul_self_inj (Nat.zero_le a) (Nat.zero_le a')).mp he
  subst haa
  refine ⟨rfl, ?_⟩
  have hv : ((ζ : K)) ^ (b * a) = ((ζ : K)) ^ (b' * a) := by
    have h1 := congrArg Units.val hu
    rwa [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val] at h1
  have h2 : b * a = b' * a := hζ.pow_inj hb hb' hv
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero ha0) h2

theorem jqN_congr {n m : ℕ} [NeZero n] [NeZero m] (h : n = m) : jqN n = jqN m := by
  subst h
  rfl

theorem sv_top (M : ℕ) [NeZero M] (ζ : Kˣ) :
    sv K ζ M 0 = coeffEmb K (qExpand ℚ M (jqN M)) := by
  rw [sv_eq_TS, iota_jqN M M]
  exact TS_congr' rfl (by rw [zero_mul, pow_zero])

theorem aeval_intermediateField_eq_zero {F₀ L : Type*} [Field F₀] [Field L]
    [Algebra F₀ L] {E : IntermediateField F₀ L} {P : Polynomial F₀} {x : E}
    (h : Polynomial.aeval (E.val x) P = 0) : Polynomial.aeval x P = 0 := by
  have h1 := Polynomial.aeval_algHom_apply E.val x P
  rw [h] at h1
  have h2 : E.val (Polynomial.aeval x P) = E.val 0 := by rw [← h1, map_zero]
  exact RingHom.injective (E.val : E →+* L) h2

theorem phiAtSeed_eval_of_injective {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}
    [NeZero n] (data : ModularPolynomialData n) (x y : R) (f : R →+* S)
    (hf : Function.Injective f) (h : (phiAtSeed data (f x)).eval (f y) = 0) :
    (phiAtSeed data x).eval y = 0 := by
  rw [← phiAtSeed_map, Polynomial.eval_map, Polynomial.eval₂_hom] at h
  exact (injective_iff_map_eq_zero f).mp hf _ h

theorem phiAtSeed_eval_symm {n : ℕ} [NeZero n] (data : ModularPolynomialData n)
    (hsym : EvalSymm data.Φ) (x y : LaurentSeries ℚ) :
    (phiAtSeed data x).eval y = (phiAtSeed data y).eval x := by
  have hhom : ∀ z : LaurentSeries ℚ,
      Polynomial.eval₂RingHom (Int.castRingHom (LaurentSeries ℚ)) z
        = (Polynomial.aeval (R := ℤ) z).toRingHom := by
    intro z
    refine Polynomial.ringHom_ext' ?_ ?_
    · exact RingHom.ext_int _ _
    · simp [Polynomial.coe_eval₂RingHom]
  rw [phiAtSeed, phiAtSeed, Polynomial.eval_map, Polynomial.eval_map, hhom x, hhom y]
  exact hsym x y

theorem mem_adjoin_jqN_of_mem_mff {M : ℕ} [NeZero M] {x : LaurentSeries ℚ}
    (hx : x ∈ modularFunctionField M) :
    x ∈ IntermediateField.adjoin ℚ⟮jq⟯ ({jqN M} : Set (LaurentSeries ℚ)) := by
  have hle : ℚ⟮jq⟯ ≤
      IntermediateField.adjoin ℚ ({jq, qExpand ℚ M jq} : Set (LaurentSeries ℚ)) :=
    IntermediateField.adjoin.mono ℚ _ _
      (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
  have hE := IntermediateField.extendScalars_adjoin hle
  have hcollapse : IntermediateField.adjoin ℚ⟮jq⟯
      ({jq, qExpand ℚ M jq} : Set (LaurentSeries ℚ))
      = IntermediateField.adjoin ℚ⟮jq⟯ ({jqN M} : Set (LaurentSeries ℚ)) := by
    refine le_antisymm (IntermediateField.adjoin_le_iff.mpr ?_)
      (IntermediateField.adjoin.mono _ _ _ ?_)
    · rintro z (rfl | rfl)
      · exact (IntermediateField.adjoin ℚ⟮jq⟯ _).algebraMap_mem jGen
      · exact IntermediateField.subset_adjoin ℚ⟮jq⟯ _ rfl
    · exact Set.singleton_subset_iff.mpr (Set.mem_insert_of_mem _ rfl)
  rw [modularFunctionField] at hx
  have h2 : x ∈ IntermediateField.extendScalars hle :=
    (IntermediateField.mem_extendScalars _).mpr hx
  rw [hE, hcollapse] at h2
  exact h2

theorem qExpand_congr {R : Type*} [CommRing R] {n m : ℕ} [NeZero n] [NeZero m]
    (h : n = m) (x : LaurentSeries R) : qExpand R n x = qExpand R m x := by
  subst h
  rfl

theorem mem_range_of_eval_eq_const {F L : Type*} [Field F] [Field L] [Algebra F L]
    (g : Polynomial F) (x : L) (s : Finset L) (hcard : g.natDegree < s.card)
    (hval : ∀ y ∈ s, Polynomial.aeval y g = x) : x ∈ (algebraMap F L).range := by
  classical
  set i := algebraMap F L
  set Q : Polynomial L := g.map i - Polynomial.C x with hQ
  have hQdeg : Q.natDegree ≤ g.natDegree := by
    refine (Polynomial.natDegree_sub_le _ _).trans ?_
    rw [Polynomial.natDegree_map, Polynomial.natDegree_C, max_eq_left (Nat.zero_le _)]
  have hQ0 : Q = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' Q s (fun y hy => ?_)
      (hQdeg.trans_lt hcard)
    rw [hQ, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_map_algebraMap,
      hval y hy, sub_self]
  have hconst : g.map i = Polynomial.C x := sub_eq_zero.mp hQ0
  refine ⟨g.coeff 0, ?_⟩
  have h2 := congrArg (fun P : Polynomial L => P.coeff 0) hconst
  simpa only [Polynomial.coeff_map, Polynomial.coeff_C_zero] using h2

theorem tight_one : Module.finrank ℚ⟮jq⟯
    (IntermediateField.adjoin ℚ⟮jq⟯ ({jqN 1} : Set (LaurentSeries ℚ)))
    = ModularCurve.dedekindPsi 1 := by
  have h1 : jqN 1 = jq := by rw [jqN, qExpand_one_apply]
  rw [h1, ModularCurve.dedekindPsi_one]
  have h2 : IntermediateField.adjoin ℚ⟮jq⟯ ({jq} : Set (LaurentSeries ℚ))
      = (⊥ : IntermediateField ℚ⟮jq⟯ (LaurentSeries ℚ)) := by
    rw [IntermediateField.adjoin_simple_eq_bot_iff, IntermediateField.mem_bot]
    exact ⟨jGen, rfl⟩
  rw [h2]
  exact IntermediateField.finrank_bot

theorem gen_one : modularFunctionField 1 = modularFunctionFieldFull 1 := by
  refine le_antisymm (modularFunctionField_le_full 1) ?_
  rw [modularFunctionFieldFull, IntermediateField.adjoin_le_iff]
  rintro x ⟨d, hne, hdvd, rfl⟩
  haveI := hne
  have hd1 : d = 1 := Nat.dvd_one.mp hdvd
  subst hd1
  rw [qExpand_one_apply]
  exact jq_mem 1

end ModularCurve.W1
p2m_reactivate "P2MW.S_ModularCurve_minpoly_jqN_map_eq_prod_slots.ModularCurve P2MW.S_ModularCurve_minpoly_jqN_map_eq_prod_slots.ModularCurve.W1"
p2m_reactivate "P2MW.S_ModularCurve_minpoly_jqN_map_eq_prod_slots.ModularCurve P2MW.S_ModularCurve_minpoly_jqN_map_eq_prod_slots.ModularCurve.W1"
