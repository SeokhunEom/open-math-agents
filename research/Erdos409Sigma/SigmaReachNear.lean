import SigmaReachObservation
import SigmaReachBox

/-! Every subpower translate has a comparable state in the same short interval. -/

namespace SigmaReach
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
open SigmaRewind (Series Middle Center)
open SigmaForecast (point state Duo Vec readAt Law InBox Tested Source Rigid Program)
open SigmaSharp (belongs)
variable {s : Series u N} {G H : ℕ → ℕ}
variable (st : Stage s p) (L : Tendsto N u atTop) (eb : Early u N b)
include st eb

lemma Stage.cap : Cap u N (observe s.A p b) (observe s.Q p b) := by
  simpa only [Series.track,startAt] using! (s.track (st.center eb).center).cap 0

lemma Stage.many :
    Broad u N (SigmaTables.input (observe s.A p b) (observe s.Q p b)) := by
  simpa only [Series.track,startAt] using! (s.track (st.center eb).center).many 0

lemma Stage.run :
    ∀ᶠ i in u,Chain (N i) (b i) (afterAt s.A p i) (afterAt s.Q p i) := by
  filter_upwards [s.good,st.room eb,st.middle] with i q e y
  refine ⟨fun j _ => q.1 (p i+j) (by omega),?_⟩
  intro j h
  simp only [afterAt,tail,←add_assoc]
  exact q.2 (p i+j) (by omega)

include L in
lemma Stage.near :
    ∀ᶠ i in u,level s p 0 i≤level s p b i ∧ level s p b i≤2*level s p 0 i := by
  filter_upwards [st.run eb,st.room eb,s.short 2,
    s.top.eventually (eventually_ge_atTop 10),L.eventually (eventually_gt_atTop 0)] with i q e bound a h
  apply SigmaThick.near h q
  apply le_trans _ bound
  nlinarith only [e,a]

lemma Stage.caps :
    (∀ᶠ i in u,observe s.A p b i≤N i^5) ∧ ∀ᶠ i in u,observe s.Q p b i≤N i^5 := by
  rw [←eventually_and]
  filter_upwards [st.single eb] with i m
  obtain ⟨a,q,_,_,v,_⟩ := m
  exact ⟨(Nat.le_mul_of_pos_right _ (pow_pos q.pos _)).trans v,
    (Nat.le_self_pow (by decide : 2≠0) _).trans ((Nat.le_mul_of_pos_left _ a.pos).trans v)⟩

#print axioms Stage.cap
#print axioms Stage.many
#print axioms Stage.run
#print axioms Stage.near
#print axioms Stage.caps
end
end SigmaReach
