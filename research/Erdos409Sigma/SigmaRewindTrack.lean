import SigmaRewindSeries

/-! Two-sided tracks at deep interior positions and their sample recurrence criterion. -/

namespace SigmaRewind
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
open SigmaWidePath (Tables suffix)
open SigmaRecurrence (atStep Follows companion block)
open SigmaTrack (read read_iff atZ Interior word word_suffix size tail failure)
open SigmaCorrespondence (Linear)
open SigmaTrack3 (Track)
open SigmaTripleStep (Cap)
open SigmaGenericPair (pair)
variable {d e m n j k : ℕ} {M p b q a r : ℕ → ℕ} {A Q : ℕ → ℕ → ℕ}
variable {c : Fin (d+1) → constants l} {v w : ℤ}
variable {x y : U u} {t : Track u N}
variable {s : Series u N}

def Series.track (s : Series u N) (h : Center s p 6) : Track u N where
  A := word s.A p
  Q := word s.Q p
  broad v := by
    intro k V b
    filter_upwards [s.wide k V b,h.room v] with i e g
    exact e (atZ p v i) (by omega)
  chain v := by
    filter_upwards [h.room v,s.good] with i a b
    rw [word_suffix _ i a.1,word_suffix _ i a.1]
    exact ⟨fun j _ => b.1 (atZ p v i+j) (by omega),
      fun j _ => by
        simp only [←add_assoc]
        exact b.2 (atZ p v i+j) (by omega)⟩
  cap v := by
    intro ε g
    filter_upwards [s.bound ε g,h.room v] with i e a
    exact e (atZ p v i) (by omega)

def Both (c : Fin (d+1) → constants l) (t : Track u N) (v : ℤ) :=
  Linear c (fun i => variableAt u (t.A i)) v ∧
    Linear c (fun i => variableAt u (t.Q i)) v

def ok (s : Series u N) (c : Fin (d+1) → constants l) (i k : ℕ) :=
  atStep (read c i) (s.A i) k ∧ atStep (read c i) (s.Q i) k

lemma criterion (h : Center s p 6) (v : ℤ) :
    Both c (s.track h) v ↔ ∀ᶠ i in u,ok s c i (atZ p v i) := by
  change Linear c (fun i => variableAt u (word s.A p i)) v ∧
    Linear c (fun i => variableAt u (word s.Q p i)) v ↔ _
  rw [read_iff,read_iff,←eventually_and]
  apply eventually_congr
  filter_upwards [h.room v] with i a
  rw [word_suffix _ i a.1,word_suffix _ i a.1]
  simp only [ok,atStep,Nat.zero_add]

#print axioms Series.track
#print axioms criterion
end
end SigmaRewind
