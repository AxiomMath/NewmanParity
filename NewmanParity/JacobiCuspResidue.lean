module

public import NewmanParity.CyclotomicCuspRing
public import NewmanParity.JacobiEtaCuspMatrices

/-! Specialization of the common cyclotomic cusp coefficient ring to width 576. -/

public section

namespace NewmanParity.SplitCuspResidue

/-- The embedded cyclotomic coefficient field at width 576. -/
noncomputable abbrev K := CyclotomicCuspRing.K 576

/-- The prime over two for the width-576 field. -/
noncomputable abbrev prime := CyclotomicCuspRing.prime 576

/-- The principal coefficient ring at width 576. -/
noncomputable abbrev A := CyclotomicCuspRing.A 576

/-- The residue field at the chosen prime over two. -/
noncomputable abbrev k := CyclotomicCuspRing.k 576

/-- The complex embedding of the localized coefficient ring. -/
noncomputable abbrev embed := CyclotomicCuspRing.embed 576

theorem embed_injective : Function.Injective embed := CyclotomicCuspRing.embed_injective 576

/-- The width-576 phase lifted to the coefficient ring. -/
noncomputable abbrev phase := CyclotomicCuspRing.phase 576

theorem embed_phase : embed (phase : A) = splitCuspRoot := by
  simpa only [integralCuspPhase, splitCuspRoot, Nat.cast_ofNat] using
    CyclotomicCuspRing.embed_phase 576

/-- The residue map at the width-576 prime. -/
noncomputable abbrev reduce := CyclotomicCuspRing.reduce 576

/-- Inclusion of the prime field. -/
noncomputable abbrev fromBinary := CyclotomicCuspRing.fromBinary 576

theorem reduce_comp_int : reduce.comp (Int.castRingHom A) =
    fromBinary.comp (Int.castRingHom (ZMod 2)) := CyclotomicCuspRing.reduce_comp_int 576

end NewmanParity.SplitCuspResidue
