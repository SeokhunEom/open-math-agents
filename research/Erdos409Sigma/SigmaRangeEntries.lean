import SigmaRangeNarrow
import SigmaRangeCommon

/-! Both coordinates and the unit fit the enlarged box. The entire span has only listed denominators. -/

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

lemma Held.mem (a : Held A Q l b) (eb : Dash u N b) :
    (point u A Q b).1∈space A Q l ∧ (point u A Q b).2∈space A Q l :=
  ⟨Submodule.subset_span (show (point u A Q b).1∈rows A Q l from
    .inr ⟨_,eb,a,.inl rfl⟩),Submodule.subset_span (show (point u A Q b).2∈rows A Q l from
    .inr ⟨_,eb,a,.inr rfl⟩)⟩

lemma one (A Q : ℕ → ℕ → ℕ) (l : Tendsto N u atTop) :
    (1 : U u)∈space A Q l :=
  Submodule.subset_span (show (1 : U u)∈rows A Q l from .inl rfl)

lemma integral (st : Album u N A Q) (L : Tendsto N u atTop) (m : x∈space A Q L) :
    x∈SigmaTables.ringAt L := by
  have a : space A Q L≤(SigmaTables.ringAt L).toSubmodule := by
    refine Submodule.span_le.mpr fun y e => ?_
    obtain ⟨f,_,rfl⟩ := whole st L e
    exact SigmaTables.includes (nat_mem L f)
  exact a m

lemma low (st : Album u N A Q) (L : Tendsto N u atTop) (pk : k≠0) (m : x∈rows A Q L) :
    Low u (big N A Q k) x := by
  rcases m with rfl|⟨_,e,_,rfl|rfl⟩
  · rw [←map_one (liftQ u),low_read]
    filter_upwards [st.fixed,(SigmaPackBox.wide L pk).eventually (eventually_gt_atTop 0)]
      with i h w
    exact ⟨1,Nat.mul_pos h.1 (pow_pos w 2),by simp⟩
  · exact (st.low pk e).1
  exact (st.low pk e).2

lemma high (st : Album u N A Q) (L : Tendsto N u atTop) (m : x∈rows A Q L) :
    x∈small (rate_top L) := by
  obtain ⟨f,w,rfl⟩ := whole st L m
  exact SigmaDouble.nat_small L w

#print axioms Held.mem
#print axioms one
#print axioms integral
#print axioms low
#print axioms high
end
end SigmaRange
