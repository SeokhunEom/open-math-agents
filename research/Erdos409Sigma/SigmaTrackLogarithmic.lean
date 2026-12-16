import SigmaTrackRecurrence
import SigmaTrackTrim

/-! A superlogarithmic series with broad states is impossible. -/

namespace SigmaTrack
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
open SigmaWidePath (Track suffix SmallChain)
open SigmaCorrespondence (Linear Both)
open SigmaRecurrence (atStep Follows)
variable {A T : ℕ → ℕ → ℕ} {d e m n j : ℕ} {a q r b z M p k : ℕ → ℕ}
variable {c : Fin (d+1) → constants l} {v : ℤ}
variable {s : Series u N}

theorem Series.logarithmic (s : Series u N) (l : Tendsto N u atTop) :
    ∃ C : ℕ,∀ᶠ i in u,s.M i < C * size (N i) := by
  obtain ⟨d,c,h⟩ := s.recurrence l
  obtain ⟨C,_,a⟩ := SigmaRecurrence.logarithmic d
  have b : Tendsto (fun i => N i^5) u atTop :=
    tendsto_atTop_mono (fun i => Nat.le_self_pow (by decide : 5≠0) (N i)) l
  refine ⟨C,?_⟩
  filter_upwards [s.good,s.long.eventually (eventually_ge_atTop d),
    l.eventually (eventually_ge_atTop C),h,b.eventually a] with i k g e t r
  exact limit s k g e t r

#print axioms Series.logarithmic
end
end SigmaTrack
