import SigmaRangeRounding

/-! The enlarged box is listed and contains each coordinate on all short horizons. -/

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

variable (st : Album u N A Q)
include st

lemma Album.short (k : ℕ) : Small u N plain (big N A Q k) := by
  have h : Small u N plain (box N A Q) := by
    apply listed_round
    filter_upwards [st.entry (const st.top 0),st.top.eventually (eventually_ge_atTop 2)] with i z n
    apply (Nat.div_le_div_right (Nat.mul_le_mul_left 2 z.2.2)).trans
    apply Nat.le_of_mul_le_mul_right _ (show 0<N i^2 by positivity)
    apply (Nat.div_mul_le_self _ _).trans
    rw [mul_comm (N i^5)]
    exact Nat.mul_le_mul_right _ (by nlinarith)
  exact (h.pair (base u N)).map fun y => y.1*(Nat.nthRoot k y.2)^2

lemma Album.size (pk : 2≤k) : ∀ᶠ i in u,big N A Q k i≤N i^5 := by
  filter_upwards [st.fixed] with i g
  exact (Nat.mul_le_mul g.2.1 (rootSquare N pk i)).trans (by rw [←pow_succ])

lemma Album.low (pk : k≠0) (eb : Dash u N b) :
    Low u (big N A Q k) (point u A Q b).1 ∧ Low u (big N A Q k) (point u A Q b).2 := by
  rw [Low,Low,←eventually_and]
  filter_upwards [st.boxed pk eb,eventually_rep_mk u (fun i => (A i (b i):ℚ)),
    eventually_rep_mk u (fun i => (Q i (b i):ℚ))] with i g x y
  exact ⟨⟨_,g.1,x⟩,⟨_,g.2,y⟩⟩

#print axioms Album.short
#print axioms Album.size
#print axioms Album.low
end
end SigmaRange
