import SigmaReachNear

/-! Uniform listed bucket for all early coordinates and all rescaling tests. -/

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

def box (s : Series u N) (p : ℕ → ℕ) (i : ℕ) :=
  bucket (N i) (level s p 0 i)

variable (st : Stage s p) (L : Tendsto N u atTop)
include st L

lemma Stage.boxed (eb : Early u N b) :
    ∀ᶠ i in u,0<box s p i ∧ box s p i≤N i^5 ∧ box s p i*N i^2≤4*level s p b i ∧
      observe s.A p b i≤box s p i ∧ observe s.Q p b i≤box s p i := by
  filter_upwards [L.eventually (eventually_ge_atTop 2),st.single eb,st.single Early.zero,
    st.near L eb] with i n e z y
  exact bounds n e.2.2.1 e.2.2.2.1 y.1 y.2 rfl z.2.2.2.2.1

lemma Stage.short : Small u N plain (box s p) := by
  apply listed_round
  filter_upwards [st.single Early.zero,L.eventually (eventually_ge_atTop 2)] with i z n
  apply (Nat.div_le_div_right (Nat.mul_le_mul_left 2 z.2.2.2.2.1)).trans
  apply Nat.le_of_mul_le_mul_right _ (show 0<N i^2 by positivity)
  apply (Nat.div_mul_le_self _ _).trans
  rw [mul_comm (N i^5)]
  exact Nat.mul_le_mul_right _ (by nlinarith)

lemma Stage.low (eb : Early u N b) :
    Low u (box s p) (row s p b).1 ∧ Low u (box s p) (row s p b).2 := by
  rw [Low,Low,←eventually_and]
  filter_upwards [st.boxed L eb,eventually_rep_mk u (fun i => (observe s.A p b i:ℚ)),
    eventually_rep_mk u (fun i => (observe s.Q p b i:ℚ))] with i g x y
  exact ⟨⟨_,g.2.2.2.1,x⟩,⟨_,g.2.2.2.2,y⟩⟩

#print axioms Stage.boxed
#print axioms Stage.short
#print axioms Stage.low
end
end SigmaReach
