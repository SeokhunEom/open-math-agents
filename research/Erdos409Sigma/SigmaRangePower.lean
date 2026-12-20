import SigmaRangeLaw

/-! Reconstruction on every subpower length yields one fixed positive power of simultaneous success. -/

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

lemma power (L : Tendsto N u atTop) {T : ℕ → ℕ → Prop}
    (h : ∀ b,Dash u N b → ∀ᶠ i in u,∀ j≤b i,T i j) :
    ∃ k : ℕ,∀ᶠ i in u,∀ j : ℕ,j^(k+1)≤N i → T i j := by
  by_contra e
  push Not at e
  have g (k : ℕ) : ∀ᶠ i in u,∃ j : ℕ,j^(k+1)≤N i ∧ ¬T i j := e k
  let P := fun i => ∃ j,¬T i j
  let a := fun i => if y : P i then Nat.find y else 0
  have m (k : ℕ) : ∀ᶠ i in u,a i^(k+1)≤N i ∧ ¬T i (a i) := by
    filter_upwards [g k] with i z
    obtain ⟨j,b,d⟩ := z
    have y : P i := ⟨j,d⟩
    unfold a
    rw [dite_eq_left y]
    exact ⟨(Nat.pow_le_pow_left (Nat.find_min' y d) _).trans b,Nat.find_spec y⟩
  have r : Dash u N a := by
    rintro (_|k)
    · simpa only [pow_zero] using L.eventually (eventually_ge_atTop 1)
    exact (m k).mono fun _ z => z.1
  obtain ⟨i,t,b⟩ := ((h a r).and (m 0)).exists
  exact b.2 (t _ le_rfl)

#print axioms power
end
end SigmaRange
