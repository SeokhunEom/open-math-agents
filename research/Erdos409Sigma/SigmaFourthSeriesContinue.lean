import SigmaFourthSeriesCenter

/-! Transfer a common linear recurrence from the first offsets through the first possible exception. -/

namespace SigmaFourthSeries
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
open SigmaFourthCap (Track scope)
open SigmaWidePath (suffix)
open SigmaTrack (read read_iff atZ Interior word word_suffix size tail failure avoids encode)
open SigmaCorrespondence (Linear)
open SigmaControlled (Both)
open SigmaRecurrence (atStep Follows)
variable {A T : ℕ → ℕ → ℕ} {d e m n j α β : ℕ} {a q r b z M p k : ℕ → ℕ}
variable {c : Fin (d+1) → constants l} {v : ℤ}

lemma Series.initial (s : Series α β u N) (l : Tendsto N u atTop) :
    ∃ d : ℕ,∃ c : Fin (d+1) → constants l,∀ k : ℕ,∀ᶠ i in u,ok s c i (s.M i+k) := by
  have h : Interior s.M s.M u := Eventually.of_forall fun _ => ⟨le_rfl,by omega⟩
  obtain ⟨d,c,g⟩ := ((s.track h).structured l).forward
  refine ⟨d,c,fun k => ?_⟩
  simpa only [atZ,←Nat.cast_add,Int.toNat_natCast] using (criterion h _).mp (g k)

theorem Series.recurrence (s : Series α β u N) (l : Tendsto N u atTop) :
    ∃ d : ℕ,∃ c : Fin (d+1) → constants l,∀ᶠ i in u,∀ k < s.M i,ok s c i (s.M i+k) := by
  obtain ⟨d,c,g⟩ := s.initial l
  refine ⟨d,c,?_⟩
  by_contra r
  obtain ⟨p,h,b,w⟩ := failure g r
  have a := ((s.track h).structured l).extend (c:=c) (fun v j => (criterion h v).mpr (w v j))
  have e : ∀ᶠ i in u,ok s c i (p i) := by
    simpa [atZ] using (criterion h 0).mp a
  obtain ⟨_,j,k⟩ := (b.and e).exists
  exact j k

#print axioms Series.initial
#print axioms Series.recurrence
end
end SigmaFourthSeries
