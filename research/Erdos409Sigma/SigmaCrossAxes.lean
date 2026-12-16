import SigmaCrossDirection

/-! A choice of either output is allowed separately for each derivative. -/

namespace SigmaCross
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
variable {u : Ultrafilter ℕ} {N q a r b C : ℕ → ℕ}

open SigmaDirections (Run Direction axes_pull axes_ind)
variable {z c : ℕ → ℕ}
theorem directions (l : Tendsto N u atTop) (cp : SigmaEnvelope.Cap C)
    (h : Run u C N q a r b z c) (i : AlgebraicIndependent ℚ (axes u q a r))
    (s : Broad u N q a r b) (t : Broad u N a q r b) :
    Direction l (axes u q a r) (variableAt u a) (variableAt u q) (variableAt u r) ∧
    Direction l (axes u q a r) (variableAt u q) (variableAt u a) (variableAt u r) := by
  constructor
  · rcases t with t|⟨o,t,j⟩
    · apply SigmaDirections.copy l (h.mono fun _ g => ⟨g.e.src.la.le,g.e.src.lq.le⟩) t i
      intro v M f l' p e
      rw [pull_at,axes_pull,pull_at,pull_at]
      exact (h.reduce p e).branchQ l' cp (axes_ind p i)
    apply direction l t i
    intro v M f l' p e
    rw [axes_pull]
    apply SigmaCross.branchQ (h.reduce p e) l' cp (axes_ind p i)
    rcases j with rfl|rfl|rfl <;> simp
  rcases s with s|⟨o,s,j⟩
  · apply SigmaDirections.copy l (h.mono fun _ g => ⟨g.e.src.lq.le,g.e.src.la.le⟩) s i
    intro v M f l' p e
    rw [pull_at,axes_pull,pull_at,pull_at]
    exact (h.reduce p e).branchA l' cp (axes_ind p i)
  apply direction l s i
  intro v M f l' p e
  rw [axes_pull]
  apply SigmaCross.branchA (h.reduce p e) l' cp (axes_ind p i)
  rcases j with rfl|rfl|rfl <;> simp

#print axioms directions
end
end SigmaCross
