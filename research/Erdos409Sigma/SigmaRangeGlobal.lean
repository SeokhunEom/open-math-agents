import SigmaRangeAccess

/-! Pass the plane and the transition from the slice back to the original level. -/

namespace SigmaRange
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
variable {c : Fin (d+1) → constants l}
variable {x y : U u} {t : Track u N}
open SigmaPackBox (Low Fit width controlled)
variable {B K : ℕ → ℕ} {I J : Type} {Z : I → U u}


open SigmaProbes
open SigmaCorrespondence (Step)
open SigmaRewind (Series Middle Center)
open SigmaForecast (point state Duo Vec readAt Law InBox Tested Source Rigid Program)
open SigmaSharp (belongs)
variable {s : Series u N} {G H : ℕ → ℕ}
open SigmaReach (Slow Stage Early roundUp dyadic listed_round bucket)
variable {R P : ℕ → ℕ} {X Y : Type}
open SigmaReach (afterAt observe row startAt nextAt bounds)
open SigmaRemove (Enough)

abbrev planeAt (A Q : ℕ → ℕ → ℕ) (b : ℕ → ℕ) (l : Tendsto N u atTop) :=
  belongs l (SigmaRange.get A b) (SigmaRange.get Q b)

variable (z : Album u N A Q) (eb : Dash u N b)
include z eb

lemma Album.independent (L : Tendsto N u atTop) :
    AlgebraicIndependent (Tables L) (pair u (SigmaRange.get A b) (SigmaRange.get Q b)) := by
  obtain ⟨M,c,s,p,h,v,rfl,rfl⟩ := z.get b eb
  rw [c.tables L]
  exact h.independent v c.top

lemma Album.exchange (L : Tendsto N u atTop) :
    planeAt A Q (b+1) L=planeAt A Q b L := by
  obtain ⟨M,c,s,p,h,v,rfl,rfl⟩ := z.get b eb
  have e : planeAt (afterAt s.A p) (afterAt s.Q p) (b+1) c.top=
      planeAt (afterAt s.A p) (afterAt s.Q p) b c.top := by
    simpa only [Track.surface,Series.track,zero_add,startAt,nextAt] using!
      (h.plane c.top v).exchange 0
  unfold planeAt belongs SigmaTables.Surface at e ⊢
  rw [c.fields L]
  exact e

lemma Album.edge : SigmaForecast.transition (point u A Q b) (point u A Q (b+1)) := by
  obtain ⟨M,_,v⟩ := z.get b eb
  exact SigmaBracketBound.step v.step

lemma Album.entry :
    ∀ᶠ i in u,(SigmaRange.get A b i).Prime ∧ (SigmaRange.get Q b i).Prime ∧ level A Q b i≤N i^5 := by
  obtain ⟨M,c,v⟩ := z.get b eb
  filter_upwards [v.single,c.le] with i e y
  exact ⟨e.1,e.2.1,e.2.2.2.2.1.trans (Nat.pow_le_pow_left y _)⟩

lemma Album.caps :
    (∀ᶠ i in u,SigmaRange.get A b i≤N i^5) ∧ ∀ᶠ i in u,SigmaRange.get Q b i≤N i^5 := by
  rw [←eventually_and]
  filter_upwards [z.entry eb] with i m
  obtain ⟨a,q,v⟩ := m
  exact ⟨(Nat.le_mul_of_pos_right _ (pow_pos q.pos _)).trans v,
    (Nat.le_self_pow (by decide : 2≠0) _).trans ((Nat.le_mul_of_pos_left _ a.pos).trans v)⟩

#print axioms Album.independent
#print axioms Album.exchange
#print axioms Album.edge
#print axioms Album.entry
#print axioms Album.caps
end
end SigmaRange
