import SigmaDriverPaths
import SigmaDriverData

/-! Extract one listed code from an arbitrary realized length. -/

namespace SigmaDriver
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
open SigmaWidePath (Tables)
open SigmaRange (Dash)
open SigmaProbes (form)

open SigmaMinor (Bounded Rich cap)
open SigmaIndex (Mark Ratio Feasible Safe View)
open SigmaPad (Guard Anchor)
open SigmaForecast (Duo readAt Program)
open SigmaTree
open SigmaProbes (lift sample form Cube Relations tensor equation)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop} {p : ℕ} [Fact p.Prime]
variable {I : Type} [Fintype I] {Z : I → U u}
variable {M : ℕ → Model I} {D : ℕ → ℕ → Duo I} {n : ℕ → ℕ}
variable {A Q : ℕ → ℕ → ℕ} {d k : ℕ}
variable {W : ℕ → (Cube I → ℚ) → Prop} {o : ℕ → I → ℚ}
variable {e f : ℕ → Duo I} {m : ℕ → ℕ}

theorem Data.read_all (g : Data l Z M W o A Q)
    (q : ∀ᶠ i in u,Trial (M i) (W i) (o i) (sample Z i) (A i) (Q i) (D i) (n i)) :
    ∃ E : ℕ → ℕ → Duo I,Small u N plain E ∧
      ∀ᶠ i in u,Same (D i) (E i) (n i+1) := by
  have a : ∀ᶠ i in u,Path (M i) (D i) (n i+1) := by
    filter_upwards [q,g.mark,g.low.eventually (eventually_ge_atTop 3),g.bounded] with i t b h e
    exact t.1.path b h e t.2
  have v : Guarded u N D (fun i => n i+1) := by
    intro p s
    have : Fact p.Prime := ⟨s⟩
    obtain ⟨x,y,z⟩ := g.guard p s
    refine ⟨x,y,?_⟩
    filter_upwards [q,z,g.low.eventually (eventually_ge_atTop p)] with i t b h
    exact t.1.unit b h
  exact ⟨_,SigmaTree.encode l (g.box.mono fun _ e => e.le) g.short a v,
    a.mono fun _ t _ j => (recordRowed t j).symm⟩

#print axioms Data.read_all
end
end SigmaDriver
