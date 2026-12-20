import SigmaForecastInduct

/-! An abstract law requires closure and rigidity only at states lying in the given finite span. -/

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

structure Law (l : Tendsto N u atTop) (B M : ℕ → ℕ) (k : ℕ) (Z : I → U u)
    (A Q : ℕ → ℕ → ℕ) : Prop where
  source : Source l B k Z
  first : InBox l B Z (point u A Q 0)
  times : ∀ b : ℕ → ℕ,(∀ᶠ i in u,b i < M i) → Small u N plain b
  price : ∀ b : ℕ → ℕ,(∀ᶠ i in u,b i < M i) →
    (point u A Q b).1∈small (rate_top l) ∧ (point u A Q b).2∈small (rate_top l)
  stay : ∀ b : ℕ → ℕ,(∀ᶠ i in u,b i < M i) →
    inSpan l Z (point u A Q b).1 → inSpan l Z (point u A Q b).2 →
    InBox l B Z (point u A Q (b+1)) ∧ InBox l B Z (point u A Q (b+1+1)) ∧
    transition (point u A Q b) (point u A Q (b+1)) ∧
    transition (point u A Q (b+1)) (point u A Q (b+1+1)) ∧
    (point u A Q (b+1)).2∉constants l ∧ Rigid l B k Z (point u A Q (b+1))

theorem Law.progress (g : Law l B M k Z A Q) (s : Setup l B k Z C)
    (p : Small u N plain e) (h : ∀ᶠ i in u,b i < M i) (m : state Z e=point u A Q b) :
    state Z (fun i => (C i).next (e i))=point u A Q (b+1) := by
  have r := g.price b h
  have a := g.source.descend (p.map Prod.fst)
    (show (state Z e).1∈small (rate_top l) by rw [m];exact r.1)
  have q := g.source.descend (p.map Prod.snd)
    (show (state Z e).2∈small (rate_top l) by rw [m];exact r.2)
  obtain ⟨u,v,x,y,z,w⟩ := g.stay b h (by rw [←m];exact a) (by rw [←m];exact q)
  exact predict g.source s p u v (by rwa [m]) y z w

#print axioms Law
#print axioms Law.progress
end
end SigmaForecast
