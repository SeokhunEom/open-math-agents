import SigmaTablesCriterion

/-! The level and a readable tuple can be used to select a readable witness. -/

namespace SigmaTables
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
open SigmaLookup (Small)
variable {u : Ultrafilter ℕ} {N q a r b : ℕ → ℕ} {l : Tendsto N u atTop}
variable {x y z : U u} {I J R S : Type} {k m : ℕ}
variable {c : ℕ → J} {f : ℕ → R} {g : ℕ → S}

lemma tabulate (u : Ultrafilter ℕ) (N : ℕ → ℕ) (m : Small u N plain f)
    (g : ℕ → R → S) : Small u N plain (fun i => g (N i) (f i)) := by
  intro k
  obtain ⟨B,p,q⟩ := m k
  exact ⟨fun n j => (B n j).image (g n),p.mono fun _ h j =>
    (Nat.pow_le_pow_left card_image_le k).trans (h j),q.mono fun _ a =>
      mem_image_of_mem _ a⟩

lemma choose_entry {L : ℕ → R → S → Prop} (h : Small u N plain f)
    (e : ∀ᶠ i in u,∃ t,L (N i) (f i) t) :
    ∃ z : ℕ → S, Small u N plain z ∧ ∀ᶠ i in u,L (N i) (f i) (z i) := by
  obtain ⟨_,t,_⟩ := e.exists
  let d := fun n y => if p : ∃ x,L n y x then p.choose else t
  refine ⟨_,tabulate u N h d,?_⟩
  filter_upwards [e] with i h
  unfold d
  rw [dite_eq_left h]
  exact h.choose_spec

def bounded (l : Tendsto N u atTop) : IntermediateField (constants l) (U u) :=
  (small (rate_top l)).toIntermediateField fun t => (mem_constants.mp t.2).1

#print axioms tabulate
#print axioms choose_entry
#print axioms bounded
end
end SigmaTables
