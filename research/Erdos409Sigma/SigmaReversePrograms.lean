import SigmaReverseCount

/-! Data and degree bounds for a simultaneous list of forward and backward rational rules. -/

namespace SigmaReverse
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
open SigmaSharp (Rule Fits Predicts Row matchesRow narrow)
open SigmaCofactor (start RareList rare_empty)
open SigmaSieve (Chain)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
open SigmaTables (localField plain_le)
open SigmaLinear (Param Family value spec slope Simple)
open Polynomial
variable {a q r x y p : ℕ → ℕ} {f g : ℕ → Param 2} {d k m n : ℕ} {X Y : U u}
variable {I J K : Type} {c : ℕ → J}
open SigmaCell (Budget Framed Scale plus rem quot)
open SigmaLinear (residue reduce_pair Batch)
variable {b z d₀ : ℕ → ℕ}
open SigmaSharp (near)
variable {M : ℕ}
variable {R S : ℕ → ℕ → Prop}
open SigmaTables (Partial)
open SigmaSharp (Walk belongs)
open SigmaGenericPair (pair)
variable {P Q : Partial l} {A T : ℕ → ℕ → ℕ}
set_option exponentiation.threshold 1100
open SigmaCertificates (base height_bound)
open SigmaPlaneDet (columns Room room)
variable {L : Fin 18 → ℕ → ℕ}
open SigmaProjection (Slopes tuple)
open SigmaSurfaceDegree (array layers Index)
variable {k₀ : Fin 18} {j₀ : Bool}
open SigmaFrame (firstTwo three)
open SigmaCofactor (shift forward)
open SigmaLabels (Known scalars le_tables)
variable {F : Subfield (U u)} {j : ℕ}
open SigmaStateRules (onForm defined_over count cost many asState add_errors entries_eq margin)
open SigmaPlace (Window window liftFamily)
open SigmaSurfaceDegree (Tile)
open SigmaSurfaceRank (propagation restrict_pair)
variable {G H : IntermediateField F (U u)} {v : I → U u}

abbrev Segment := ℕ × ℕ × ℕ × ℕ × ℕ
abbrev Sample (m : ℕ) := (ℕ × ℕ) × (Fin m → Segment)
abbrev Plan (m : ℕ) := Fin m → Rule × Rule

def segment (a q : ℕ → ℕ) (j : ℕ) : Segment :=
  (a j,q j,q (j+1),a (j+1),q (j+2))

def record (m : ℕ) (a q : ℕ → ℕ) : Sample m :=
  ((q 0,a 0),fun j => segment a q j.val)

def atStep (d : ℕ) (b : Prop) (w : Segment) (p : Rule × Rule) :=
  (Fits d p.1 ∧ Predicts p.1 w.1 w.2.1 w.2.2.1 w.2.2.2.2) ∧
  (b → Fits d p.2 ∧ Predicts p.2 w.2.2.2.1 w.2.2.1 w.2.2.2.2 w.2.1)

def works (d : ℕ) (t : Sample m) (p : Plan m) :=
  ∃ E : Finset ℕ,E.card≤2 ∧ ∀ j : Fin m,atStep d (j.val ∉ E) (t.2 j) (p j)

lemma fits_mono {f : Rule} (t : d≤k) (s : Fits d f) : Fits k f :=
  ⟨s.1.trans t,s.2.trans t⟩

lemma atStep_mono {w : Segment} {p : Rule × Rule} {b : Prop}
    (t : d≤k) (s : atStep d b w p) : atStep k b w p :=
  ⟨⟨fits_mono t s.1.1,s.1.2⟩,fun h => ⟨fits_mono t (s.2 h).1,(s.2 h).2⟩⟩

lemma works_mono {w : Sample m} {p : Plan m} (t : d≤k) (s : works d w p) :
    works k w p := by
  obtain ⟨E,a,e⟩ := s
  exact ⟨E,a,fun i => atStep_mono t (e i)⟩

#print axioms fits_mono
#print axioms atStep_mono
#print axioms works_mono
end
end SigmaReverse
