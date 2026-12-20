import SigmaEchoScalars

/-! Intersection with the local ring at the new prime gives a valuation ring inside the chosen subfield. -/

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

abbrev localRing (H : Subfield (U u)) (y : ℕ → ℕ) := H.toSubring ⊓ place u y

lemma divides {f g : localRing H y} (n : f≠0) (e : g.val/f.val∈place u y) : f∣g := by
  refine ⟨⟨g.val/f.val,H.div_mem g.property.1 f.property.1,e⟩,?_⟩
  exact Subtype.ext (mul_div_cancel₀ g.val (show f.val≠0 from
    fun z => n (Subtype.ext z))).symm

lemma chain (p : ∀ᶠ i in u,(y i).Prime) (f g : localRing H y) : f∣g ∨ g∣f := by
  by_cases hf : f=0
  · exact .inr (hf.symm ▸ dvd_zero _)
  by_cases hg : g=0
  · exact .inl (hg.symm ▸ dvd_zero _)
  by_cases a : g.val/f.val∈place u y
  · exact .inl (divides hf a)
  exact .inr (divides hg (by simpa only [inv_div] using valuation p a))

lemma unit (p : ∀ᶠ i in u,(y i).Prime) (f : localRing H y) (h : ¬Vanishes u y f.val) :
    IsUnit f := by
  obtain ⟨n,_,e⟩ := (local_unit p f.property.2).mp h
  exact isUnit_iff_exists_inv.mpr ⟨⟨f.val⁻¹,H.inv_mem f.property.1,e⟩,Subtype.ext (mul_inv_cancel₀ n)⟩

#print axioms localRing
#print axioms divides
#print axioms chain
#print axioms unit
end
end SigmaEcho
