import SigmaLabelsClosed

/-! Choose an auxiliary tuple consistently at each fixed level and label. -/

namespace SigmaLabels
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open Module KaehlerDifferential SigmaVojta IntermediateField
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaVolumeTest SigmaLookup SigmaDenominators
open SigmaVolumeModel
open SigmaRelativeBudget
open SigmaIntersection SigmaTripleCharts SigmaDense
open SigmaGenericPair (variableAt)
open SigmaCopies (pull pull_at)
open SigmaTables (Broad constants plain atIndex)
open SigmaGenericPair (variableAt)
open SigmaFrame SigmaSharp Polynomial
variable {u : Ultrafilter ℕ} {N a q r z : ℕ → ℕ} {l : Tendsto N u atTop}
variable {x y : U u} {I J R S : Type} {d k m : ℕ}
variable {c : ℕ → J} {f : ℕ → R} {g : ℕ → S}

lemma tabulate (u : Ultrafilter ℕ) (N : ℕ → ℕ) (m : Known u N c f)
    (g : ℕ → R → S) : Known u N c (fun i => g (N i) (f i)) := by
  obtain ⟨p,e⟩ := m
  exact ⟨fun n t => g n (p n t),e.mono fun i h => congrArg (g (N i)) h⟩

lemma choose_entry {L : ℕ → R → S → Prop} (h : Known u N c f)
    (e : ∀ᶠ i in u,∃ t,L (N i) (f i) t) :
    ∃ z : ℕ → S, Known u N c z ∧ ∀ᶠ i in u,L (N i) (f i) (z i) := by
  obtain ⟨_,t,_⟩ := e.exists
  let d := fun n y => if p : ∃ x,L n y x then p.choose else t
  refine ⟨_,tabulate u N h d,?_⟩
  filter_upwards [e] with i h
  unfold d
  rw [dite_eq_left h]
  exact h.choose_spec

def bounded (l : Tendsto N u atTop) (c : ℕ → J) : IntermediateField (scalars l c) (U u) :=
  (small (rate_top l)).toIntermediateField fun t => t.property.1

def raw (l : Tendsto N u atTop) (c : ℕ → J) : IntermediateField (scalars l c) (U u) :=
  (exactField u N c).toIntermediateField fun t => t.property.2

#print axioms tabulate
#print axioms choose_entry
end
end SigmaLabels
