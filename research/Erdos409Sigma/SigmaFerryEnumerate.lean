import SigmaFerryCountable

/-! Coding the tail in any enumeration preserves the replacement relations in the original well ordering. -/

namespace SigmaFerry
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta hiding ratio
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
open SigmaContact (source output G)
open SigmaIncline (Admits Mode local_price lift_options point ratio Split earn)
open SigmaPitch (enlarge Pays)
open SigmaEcho (Response Low Control Data Motion)
open IntermediateField
open OAI.NumberTheory.Transcendence.FieldDerivation
variable {u : Ultrafilter ℕ} {M a q r y b : ℕ → ℕ} {l : Tendsto M u atTop}
variable {x z w s : U u} {H E : IntermediateField ℚ (U u)}
variable {D : Derivation ℚ (U u) (U u)} {ε C : ℝ}
open SigmaQuota (line Wins Row slope)
open SigmaLookup (Base)
open SigmaBeam (Observation)
variable {w₀ : ℕ}
open SigmaSequence (desk Fuel Ledger)
open SigmaQuota (Cells primes)
variable {I : Type} [LinearOrder I] [WellFoundedLT I]
variable {Q R A B Y : I → ℕ → ℕ} {S : Set (U u)} {v : ℝ}
open SigmaTri (cl)
open SigmaSequence (stage prescribe Contains)
open SigmaLookup (Short lookup)
variable {c : I → U u} {m k n : ℕ} {X : ℕ → ℕ} {L : ℕ → ℕ}

lemma enumerate (h : Ledger M S A Q R Y B) (g : Fuel l S v)
    (e : ℕ ≃ I) (m : ℕ) :
    ∃ (c : I → U u) (k : ℕ) (L : ℕ → ℕ), (∀ i,prescribe u S Q R i (c i)) ∧
      Short (m+1) u M L ∧ ∀ j,c (e (j+k))∈lookup l L := by
  obtain ⟨C,b,a⟩ := SigmaQuota.total l
  have p := h.budget g b a
  obtain ⟨d,y,t⟩ := SigmaParcel.uniform (R:=fun j => prescribe u S Q R (e j)) l
    (fun i => p.finite _) ((p.costs l).comp_injective e.injective)
  obtain ⟨k,f⟩ := t (1/((m:ℝ)+1)) (by positivity)
  obtain ⟨L,b,z⟩ := SigmaSequence.label l f
  refine ⟨d ∘ e.symm,k,L,?_,b,?_⟩
  · intro i
    simpa only [Function.comp_apply,e.apply_symm_apply] using y (e.symm i)
  intro j
  simpa only [Function.comp_apply,e.symm_apply_apply] using z j

#print axioms enumerate
end
end SigmaFerry
