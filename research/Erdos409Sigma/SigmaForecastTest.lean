import SigmaForecastSetup

/-! Transport the step and the size conditions to and from a sample machine. -/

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

abbrev state (Z : I → U u) (e : ℕ → Duo I) :=
  (form (lift u (fun i => (e i).1)) Z,form (lift u (fun i => (e i).2)) Z)

def transition (x y : U u × U u) := Step x.1 x.2 y.1 y.2
def easy (l : Tendsto N u atTop) (B : ℕ → ℕ) (Z : I → U u) (x : U u) :=
  inSpan l Z x ∧ Low u B x

lemma Setup.transfer (s : Setup l B k Z C)
    (p : Small u N plain e) (q : Small u N plain f) :
    transition (state Z e) (state Z f) ↔ ∀ᶠ i in u,
      (C i).laws (equation (C i).one (e i).1 (e i).2 (f i).1 (f i).2) :=
  SigmaProbes.transfer s.valid s.one (s.listed.map Machine.one)
    (p.map Prod.fst) (p.map Prod.snd) (q.map Prod.fst) (q.map Prod.snd)

lemma Setup.enough (s : Setup l B k Z C) (c : I → constants l)
    (a : Low u B (form (coords l c) Z)) :
    ∀ᶠ i in u,(C i).ok (SigmaProbes.sample (coords l c) i) := by
  filter_upwards [s.ok.completeness c a] with i w
  rwa [Machine.ok,s.box,s.bound]

lemma Setup.use (s : Setup l B k Z C) (x : ℕ → Vec I) (w : ∀ᶠ i in u,(C i).ok (x i)) :
    Fit u B (width k N) (form (lift u x) Z) := by
  apply s.ok.soundness
  filter_upwards [w] with i v
  rwa [Machine.ok,s.box,s.bound] at v

#print axioms Setup.transfer
#print axioms Setup.enough
#print axioms Setup.use
end
end SigmaForecast
