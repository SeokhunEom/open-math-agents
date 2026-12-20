import SigmaEchoSplit

/-! Give the residue field the induced algebra structure over any characteristic-zero coefficient field. -/

namespace SigmaEcho
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open ArithmeticJacobian
open SigmaUltralog hiding source
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank (cross cast_cross ord_strict unit_of unit_nat fee_bound ld at_fixed
  ld_div ld_pow profit ord_prod select_bound)
open SigmaTall (PowerPart exists_part switch_val)
open SigmaPlace SigmaVolumeTest
open SigmaSpin (Vanishes local_unit)
open SigmaLocalization (valuation)
open SigmaLookup (rate rate_top)
open SigmaContact (Flow ShortOrder box powers source output Resonance)
open SigmaLookup (Base)
open SigmaDenominators (regular cost mem_regular cost_le cost_pos nat_mem)
open SigmaSum (size size_mul size_sub)
open SigmaExcess (den_eq split_height)
variable {u : Ultrafilter ℕ} {M a q r y b : ℕ → ℕ} {l : Tendsto M u atTop}
variable {x z w : U u} {c d : ℝ} {p : ∀ᶠ i in u,(y i).Prime}
variable {H F : Subfield (U u)} {K : Subring (U u)} {T : ℕ → ℝ}
variable {D : U u → U u}

lemma residue {K : Type} [CommRing K] {F : Type} [Field F] [CharZero F] [Algebra F K]
    (p : ∀ᶠ i in u,(y i).Prime) (f : K →+* U u) (h : ∀ w,f w∈place u y) :
    ∃ R : Type,∃ _ : Field R,∃ _ : Algebra F R,∃ _ : CharZero R,
      ∃ φ : K →ₐ[F] R,∀ w,φ w=0 ↔ Vanishes u y (f w) := by
  obtain ⟨R,g,z,e⟩ := SigmaSpin.reduce_at p f h
  let _ : Algebra F R := (z.comp (algebraMap F K)).toAlgebra
  let φ : K →ₐ[F] R := { z with commutes' := fun _ => rfl }
  exact ⟨R,g,inferInstance,Algebra.charZero_of_charZero F R,φ,e⟩

#print axioms residue
end
end SigmaEcho
