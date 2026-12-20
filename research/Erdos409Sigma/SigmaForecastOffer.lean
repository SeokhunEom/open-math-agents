import SigmaForecastTest

/-! The actual first two successors certify existence of a permitted choice. -/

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

def InBox (l : Tendsto N u atTop) (B : ℕ → ℕ) (Z : I → U u) (t : U u × U u) :=
  easy l B Z t.1 ∧ easy l B Z t.2

lemma Setup.offer (s : Setup l B k Z C) {y : U u × U u}
    (b : InBox l B Z y) :
    ∃ f : ℕ → Duo I,Small u N plain f ∧ state Z f=y ∧
      (∀ᶠ i in u,(C i).ok (f i).1 ∧ (C i).ok (f i).2) ∧
      (y.2∉constants l → ∀ᶠ i in u,Fresh (C i).one (f i).2) := by
  obtain ⟨a,j⟩ := expand b.1.1
  obtain ⟨q,t⟩ := expand b.2.1
  refine ⟨_,(SigmaProbes.listed a).pair (SigmaProbes.listed q),?_,?_,?_⟩
  · simp only [state,lift_sample,j,t,Prod.mk.eta]
  · exact (s.enough a (j.symm ▸ b.1.2)).and (s.enough q (t.symm ▸ b.2.2))
  intro m
  apply (fresh_read (fun i => (C i).one) (SigmaProbes.sample (coords l q))).mp
  rw [lift_sample]
  exact fresh_out l _ _ s.scalar (fun i => (q i).property) s.one (by rwa [t])

lemma Setup.ready (s : Setup l B k Z C) (p : Small u N plain e) {y z : U u × U u}
    (a : InBox l B Z y) (b : InBox l B Z z)
    (u₁ : transition (state Z e) y) (u₂ : transition y z)
    (n : y.2∉constants l) :
    ∀ᶠ i in u,(C i).allows (e i) ((C i).choice (e i)).1 ((C i).choice (e i)).2 := by
  obtain ⟨f,l₁,rfl,h,d⟩ := s.offer a
  obtain ⟨g,l₂,rfl,w,_⟩ := s.offer b
  filter_upwards [h,d n,w,(s.transfer p l₁).mp u₁,(s.transfer l₁ l₂).mp u₂]
    with i h d w F G
  exact Machine.chosen (a:=f i) (b:=g i) ⟨h.1,h.2,w.1,w.2,d,F,G⟩

#print axioms Setup.offer
#print axioms Setup.ready
end
end SigmaForecast
