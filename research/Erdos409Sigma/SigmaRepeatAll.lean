import SigmaRepeatInterval

/-! Selecting a single bad index gives simultaneous control along any sufficiently short prefix. -/

namespace SigmaRepeat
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
open SigmaRange (Dash Album Frame)
variable {D : ℕ → ℕ → Duo I} {b₀ : ℕ → I → ℕ} {tags : I → Option Bool}

lemma allShort {S : ℕ → ℕ → Prop}
    (h : ∀ b,Dash u N b → ∀ᶠ i in u,S i (b i)) (m : Dash u N M) :
    ∀ᶠ i in u,∀ j≤M i,S i j := by
  by_contra e
  have y : ∀ᶠ i in u,∃ j≤M i,¬S i j := by
    filter_upwards [Ultrafilter.eventually_not.mpr e] with i z
    push Not at z
    exact z
  choose! b p q using fun i (d : ∃ j≤M i,¬S i j) => d
  obtain ⟨i,z,t⟩ := (y.and (h b (m.mono (y.mono p)))).exists
  exact q i z t

lemma power (L : Tendsto N u atTop) {S : ℕ → ℕ → Prop}
    (h : ∀ b,Dash u N b → ∀ᶠ i in u,S i (b i)) :
    ∃ k : ℕ,∀ᶠ i in u,∀ j : ℕ,j^(k+1)≤N i → S i j :=
  SigmaRange.power L fun _ m => allShort h m

#print axioms allShort
#print axioms power
end
end SigmaRepeat
