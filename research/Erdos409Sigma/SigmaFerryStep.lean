import SigmaFerrySpace

/-! A prime split with polynomially bounded coordinates and a large square at the following state. -/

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

structure Step (u : Ultrafilter ℕ) (M a q r y b : ℕ → ℕ) : Prop where
  pa : ∀ᶠ i in u,(a i).Prime
  pq : ∀ᶠ i in u,(q i).Prime
  pr : ∀ᶠ i in u,(r i).Prime
  py : ∀ᶠ i in u,(y i).Prime
  dis : ∀ᶠ i in u,a i≠q i ∧ a i≠r i ∧ q i≠r i
  high : ∀ᶠ i in u,M i≤ y i
  bn : ∀ᶠ i in u,0< b i
  bound : ∃ w : ℕ,∀ᶠ i in u,a i≤ M i^w ∧ q i≤ M i^w ∧ r i≤ M i^w
  eq : output (N u a) (N u q) (N u r)=N u b*N u y^2

lemma Step.short (g : Step u M a q r y b) (l : Tendsto M u atTop) :
    N u q∈small (rate_top l) := by
  obtain ⟨w,e⟩ := g.bound
  exact bounded l (w₀:=w) ((g.pq.and e).mono fun _ k => ⟨k.1.pos,k.2.2.1⟩)

lemma Step.bundle (g : Step u M a q r y b) (l : Tendsto y u atTop) :
    SigmaPitch.primeField u a q r ≤ small (rate_top l) := by
  obtain ⟨w,e⟩ := g.bound
  have k := (e.and g.high).mono fun i p =>
    And.intro p.1 (Nat.pow_le_pow_left p.2 w)
  apply SigmaPitch.least
  · exact bounded l (w₀:=w) ((g.pa.and k).mono fun _ h => ⟨h.1.pos,h.2.1.1.trans h.2.2⟩)
  · exact bounded l (w₀:=w) ((g.pq.and k).mono fun _ h => ⟨h.1.pos,h.2.1.2.1.trans h.2.2⟩)
  exact bounded l (w₀:=w) ((g.pr.and k).mono fun _ h => ⟨h.1.pos,h.2.1.2.2.trans h.2.2⟩)

#print axioms Step
#print axioms Step.short
#print axioms Step.bundle
end
end SigmaFerry
