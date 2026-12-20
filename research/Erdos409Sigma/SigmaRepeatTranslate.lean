import SigmaRepeatCodes

/-! Express each shifted basis entry by the unshifted program at the matching position. -/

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

def matrix (t : I → Option Bool) (d : ℕ → Duo I) (r : I → ℕ) (h : ℕ) (j : I) :
    Vec I :=
  match t j with
  | none => fun z => if z=j then 1 else 0
  | some true => (d (r j+h)).1
  | some false => (d (r j+h)).2

variable [Fintype I]

lemma translate {a q x y : ℕ → ℕ} {h : ℕ} {r : I → ℕ} {d : ℕ → Duo I}
    {z z' : Vec I} (v : ∀ j,z j=pick a q (tags j) (r j))
    (w : ∀ j,z' j=pick x y (tags j) (r j))
    (g : ∀ j,x j=a (j+h) ∧ y j=q (j+h))
    (e : ∀ j,readAt (d (r j+h)) z (a (r j+h)) (q (r j+h))) :
    (fun j => form (matrix tags d r h j) z)=z' := by
  funext j
  rw [w]
  have b := v j
  rcases u : tags j with _|(_|_)
  · simp only [u,pick] at b
    simp [matrix,u,pick,form,b]
  · simpa only [matrix,u,pick,(g (r j)).2] using (e j).2
  simpa only [matrix,u,pick,(g (r j)).1] using (e j).1

#print axioms translate
end
end SigmaRepeat
