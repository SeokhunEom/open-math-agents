import SigmaTrackCoefficients
import SigmaTrackSegments

/-! Any shift in the middle of the sample has the continuation theorem. -/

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

def Series.track (s : Series u N) (h : Interior s.M p u) : Track u N where
  A := word s.A p
  Q := word s.Q p
  broad v := s.broad (atZ p v) ((h.room s.long v).mono fun _ a => by omega)
  chain v := by
    filter_upwards [h.room s.long v,s.good] with i a b
    rw [word_suffix _ i a.1,word_suffix _ i a.1]
    exact ⟨⟨fun j _ => b.1.1 (atZ p v i+j) (by omega),
      fun j _ => by
        simp only [←add_assoc]
        exact b.1.2 (atZ p v i+j) (by omega)⟩,fun j _ => b.2 (atZ p v i+j) (by omega)⟩

def ok (s : Series u N) (c : Fin (d+1) → constants l) (i k : ℕ) :=
  atStep (read c i) (s.A i) k ∧ atStep (read c i) (s.Q i) k

lemma criterion (h : Interior s.M p u) (v : ℤ) :
    Both c ((s.track h).path l) v ↔ ∀ᶠ i in u,ok s c i (atZ p v i) := by
  change Linear c (fun i => variableAt u (word s.A p i)) v ∧
    Linear c (fun i => variableAt u (word s.Q p i)) v ↔ _
  rw [read_iff,read_iff,←eventually_and]
  apply eventually_congr
  filter_upwards [h.room s.long v] with i a
  rw [word_suffix _ i a.1,word_suffix _ i a.1]
  simp only [ok,atStep,Nat.zero_add]

#print axioms Series.track
#print axioms criterion
end
end SigmaTrack
