import SigmaRewindTrack

/-! Pass the entire uniformly bounded family to an ultrafilter selecting successively larger interior shifts. -/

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
open SigmaStack (Stack gather gather_pair)
variable {o : Ultrafilter ℕ} (P : Stack u o)

def Series.stack (s : Series u N) : Series o (SigmaStack.size N) where
  M := SigmaStack.size s.M
  A := gather fun _ => s.A
  Q := gather fun _ => s.Q
  long k := by
    apply P
    exact .of_forall fun j => by simpa only [SigmaStack.size,gather_pair] using s.long k
  short k := by
    apply P
    exact .of_forall fun j => by simpa only [SigmaStack.size,gather_pair] using s.short k
  good := by
    apply P
    exact .of_forall fun j => by simpa only [SigmaStack.size,gather_pair] using s.good
  bound ε r := by
    apply P
    exact .of_forall fun j => by simpa only [rate,SigmaStack.size,gather_pair] using s.bound ε r
  wide k V h := by
    apply P
    exact .of_forall fun j => by simpa only [SigmaStack.size,gather_pair] using s.wide k V h

def shift (p : ℕ → ℕ) := gather fun j i => p i+j

lemma Center.stack (h : Center s p 4) : Center (s.stack P) (shift p) 5 := by
  apply P
  refine .of_forall fun j => ?_
  filter_upwards [h,s.top.eventually (eventually_ge_atTop j)] with i r e
  simp only [Series.stack,shift,SigmaStack.size,gather_pair]
  omega

#print axioms Series.stack
#print axioms Center.stack
end
end SigmaRewind
