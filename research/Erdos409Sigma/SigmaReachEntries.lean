import SigmaReachEnclosure
import SigmaReachSpan

/-! Every member of the observed span has listed denominators, and the spanning entries are small. -/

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

lemma Held.mem (a : Held s p l b) (eb : Early u N b) :
    (row s p b).1∈space s p l ∧ (row s p b).2∈space s p l :=
  ⟨Submodule.subset_span (show (row s p b).1∈rows s p l from
    .inr ⟨_,eb,a,.inl rfl⟩),Submodule.subset_span (show (row s p b).2∈rows s p l from
    .inr ⟨_,eb,a,.inr rfl⟩)⟩

lemma one (s : Series u N) (p : ℕ → ℕ) (l : Tendsto N u atTop) :
    (1 : U u)∈space s p l :=
  Submodule.subset_span (show (1 : U u)∈rows s p l from .inl rfl)

lemma integral (st : Stage s p) (L : Tendsto N u atTop) (m : x∈space s p L) :
    x∈SigmaTables.ringAt L := by
  have a : space s p L≤(SigmaTables.ringAt L).toSubmodule := by
    refine Submodule.span_le.mpr fun y e => ?_
    obtain ⟨f,_,rfl⟩ := whole st L e
    exact SigmaTables.includes (nat_mem L f)
  exact a m

lemma low (st : Stage s p) (L : Tendsto N u atTop) (m : x∈rows s p L) :
    Low u (box s p) x := by
  rcases m with rfl|⟨_,e,_,rfl|rfl⟩
  · rw [←map_one (liftQ u),low_read]
    exact (st.boxed L Early.zero).mono fun i j => ⟨1,j.1,by simp⟩
  · exact (st.low L e).1
  exact (st.low L e).2

lemma high (st : Stage s p) (L : Tendsto N u atTop) (m : x∈rows s p L) :
    x∈small (rate_top L) := by
  obtain ⟨f,w,rfl⟩ := whole st L m
  exact SigmaDouble.nat_small L w

#print axioms Held.mem
#print axioms one
#print axioms integral
#print axioms low
#print axioms high
end
end SigmaReach
