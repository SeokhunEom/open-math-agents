import SigmaFrameDescent

/-! A value determined by the level and one label, with no extra list. -/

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

def Known (u : Ultrafilter ℕ) (N : ℕ → ℕ) (c : ℕ → J) (f : ℕ → R) :=
  ∃ H : ℕ → J → R,∀ᶠ i in u,f i=H (N i) (c i)

lemma label (u : Ultrafilter ℕ) (N : ℕ → ℕ) (c : ℕ → J) :
    Known u N c c := ⟨fun _ t => t,.of_forall fun _ => rfl⟩

lemma Known.congr (a : Known u N c f) {v : ℕ → R} (m : f=ᶠ[u]v) :
    Known u N c v := by
  obtain ⟨p,k⟩ := a
  exact ⟨p,m.mp (k.mono fun i h e => e.symm.trans h)⟩

lemma Known.map (a : Known u N c f) (v : R → S) : Known u N c (fun i => v (f i)) := by
  obtain ⟨p,k⟩ := a
  exact ⟨fun n t => v (p n t),k.mono fun _ h => congrArg _ h⟩

lemma Known.pair (a : Known u N c f) (b : Known u N c g) :
    Known u N c (fun i => (f i,g i)) := by
  obtain ⟨p,k⟩ := a
  obtain ⟨q,j⟩ := b
  exact ⟨fun n t => (p n t,q n t),(k.and j).mono fun _ h => Prod.ext h.1 h.2⟩

lemma tuple [Fintype I] {v : ℕ → I → R} (h : ∀ t,Known u N c (fun i => v i t)) :
    Known u N c v := by
  choose p e using h
  exact ⟨fun n y t => p t n y,eventually_all.mpr e |>.mono fun _ m => funext m⟩

lemma small_label (s : Small u N plain c) (d : Known u N c f) : Small u N plain f := by
  obtain ⟨p,h⟩ := d
  exact (SigmaTables.tabulate u N s p).congr (Filter.EventuallyEq.symm h)

#print axioms label
#print axioms Known.congr
#print axioms Known.map
#print axioms Known.pair
#print axioms tuple
#print axioms small_label
end
end SigmaLabels
