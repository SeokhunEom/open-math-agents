import SigmaForecastOffer
import SigmaForecastAdmissible

/-! Two-step tests with a rigid middle state determine the actual next pair. -/

namespace SigmaForecast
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
open SigmaPackBox (Low Fit width controlled)
variable {B K : ℕ → ℕ} {I J : Type} {Z : I → U u}


open SigmaProbes
open SigmaCorrespondence (Step)
variable [Fintype I] {C : ℕ → Machine I d} {e f g : ℕ → Duo I}

def Rigid (l : Tendsto N u atTop) (B : ℕ → ℕ) (k : ℕ) (Z : I → U u)
    (y : U u × U u) :=
  ∀ a b : U u × U u,a.1*a.2^2=y.1*y.2^2 → transition a b → a.2∉constants l →
    Tested l B k Z a.1 → Tested l B k Z a.2 → Tested l B k Z b.1 → Tested l B k Z b.2 → a=y

theorem predict (v : Source l B k Z) (s : Setup l B k Z C) (p : Small u N plain e)
    {y z : U u × U u} (a : InBox l B Z y) (b : InBox l B Z z)
    (u₁ : transition (state Z e) y) (u₂ : transition y z)
    (n : y.2∉constants l) (r : Rigid l B k Z y) :
    state Z (fun i => (C i).next (e i))=y := by
  have w := s.ready p a b u₁ u₂ n
  let f := fun i => ((C i).choice (e i)).1
  let g := fun i => ((C i).choice (e i)).2
  have c : Small u N plain f := (s.listed.pair p).map fun t => t.1.next t.2
  have d : Small u N plain g := (s.listed.pair p).map fun t => (t.1.choice t.2).2
  have j := (s.transfer p c).mpr (w.mono fun _ t => t.2.2.2.2.2.1)
  have h := (s.transfer c d).mpr (w.mono fun _ t => t.2.2.2.2.2.2)
  have z₀ : (state Z f).1*(state Z f).2^2=y.1*y.2^2 :=
    add_right_cancel (Eq.trans j (Eq.symm u₁))
  exact r (state Z f) (state Z g) z₀ h
    (v.out s (c.map Prod.snd) (w.mono fun _ t => t.2.2.2.2.1))
    (v.good s (c.map Prod.fst) (w.mono fun _ t => t.1))
    (v.good s (c.map Prod.snd) (w.mono fun _ t => t.2.1))
    (v.good s (d.map Prod.fst) (w.mono fun _ t => t.2.2.1))
    (v.good s (d.map Prod.snd) (w.mono fun _ t => t.2.2.2.1))

#print axioms Rigid
#print axioms predict
end
end SigmaForecast
