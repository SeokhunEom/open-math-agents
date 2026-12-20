import SigmaCrossRecurrence

/-! Center long finite series satisfying the adjacent cofactor bound at a variable interior position. -/

namespace SigmaCrossSeries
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
open SigmaCrossPath (Track)
open SigmaCross (scope)
open SigmaWidePath (suffix)
open SigmaTrack (read read_iff atZ Interior word word_suffix size tail failure avoids encode)
open SigmaCorrespondence (Linear)
open SigmaControlled (Both)
open SigmaRecurrence (atStep Follows)
variable {A T : ℕ → ℕ → ℕ} {d e m n j α β : ℕ} {a q r b z M p k : ℕ → ℕ}
variable {c : Fin (d+1) → constants l} {v : ℤ}

def Good (α β : ℕ) (N M : ℕ) (a q : ℕ → ℕ) :=
  Chain N (4*M+4) a q ∧ ∀ j < 4*M+4,scope α β N (a j) (a (j+1))

structure Series (α β : ℕ) (u : Ultrafilter ℕ) (N : ℕ → ℕ) where
  width : α < β
  M : ℕ → ℕ
  A : ℕ → ℕ → ℕ
  Q : ℕ → ℕ → ℕ
  long : Tendsto M u atTop
  good : ∀ᶠ i in u,Good α β (N i) (M i) (A i) (Q i)
  broad : ∀ p : ℕ → ℕ,(∀ᶠ i in u,p i≤4*M i+4) →
    Broad u N (fun i => A i (p i)*Q i (p i)^2)

variable {s : Series α β u N}

def Series.track (s : Series α β u N) (h : Interior s.M p u) : Track α β u N where
  width := s.width
  A := word s.A p
  Q := word s.Q p
  broad v := s.broad (atZ p v) ((h.room s.long v).mono fun _ a => by omega)
  chain v := by
    filter_upwards [h.room s.long v,s.good] with i a b
    rw [word_suffix _ i a.1,word_suffix _ i a.1]
    exact ⟨⟨fun j _ => b.1.1 (atZ p v i+j) (by omega),
      fun j _ => by
        simp only [←add_assoc]
        exact b.1.2 (atZ p v i+j) (by omega)⟩,fun j _ => by simpa only [add_assoc] using b.2 (atZ p v i+j) (by omega)⟩

def ok (s : Series α β u N) (c : Fin (d+1) → constants l) (i k : ℕ) :=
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
end SigmaCrossSeries
