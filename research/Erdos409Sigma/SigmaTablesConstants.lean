import SigmaTablesClosed

/-! The field of polynomial height rationals given by subpower tables is relatively algebraically closed. -/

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

abbrev plain : ℕ → Unit := fun _ => ()

def constants (l : Tendsto N u atTop) : Subfield (U u) :=
  small (rate_top l) ⊓ (lookup l plain).toSubfield

lemma mem_constants : x∈constants l ↔ x∈small (rate_top l) ∧ x∈lookup l plain := Iff.rfl

lemma algebraic (a : IsAlgebraic (constants l) x) : x∈constants l := by
  obtain ⟨P,h,e⟩ := a
  rw [Polynomial.aeval_def,←Polynomial.eval_map] at e
  exact ⟨SigmaVojta.closed (rate_top l) (algebraMap (constants l) (U u))
    (fun t => (mem_constants.mp t.2).1) P h e,
    read_closed (l:=l) plain (algebraMap (constants l) (U u))
    (fun t => (mem_constants.mp t.2).2) P h e⟩

lemma plain_le (l : Tendsto N u atTop) (c : ℕ → J) :
    constants l ≤ (lookup l c).toSubfield := by
  intro x h
  change x∈lookup l c
  rw [mem_lookup]
  intro k
  obtain ⟨B,a,b⟩ := mem_lookup.mp (mem_constants.mp h).2 k
  exact ⟨fun n _ => B n (),a.mono fun _ hn _ => hn (),b⟩

def localField (l : Tendsto N u atTop) (c : ℕ → J) :
    IntermediateField (constants l) (U u) :=
  (lookup l c).toSubfield.toIntermediateField fun x => plain_le l c x.2

lemma initial (l : Tendsto N u atTop) : Base l ≤ constants l := by
  intro x h
  refine mem_constants.mpr ⟨?_,(lookup l plain).algebraMap_mem (⟨x,h⟩ : Base l)⟩
  exact mem_bddHeight.mpr ⟨1,mem_little.mp h 1 zero_lt_one⟩

#print axioms mem_constants
#print axioms algebraic
#print axioms plain_le
#print axioms initial
end
end SigmaTables
