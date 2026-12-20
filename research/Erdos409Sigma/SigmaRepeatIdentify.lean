import SigmaRepeatCodes

/-! Equal evaluations of listed rational rows force equality of the rows. -/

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

variable [Fintype I]

lemma identified (m : LinearIndependent (Tables l) Z) {f g : ℕ → Vec I}
    (a : Small u N plain f) (b : Small u N plain g)
    (e : ∀ᶠ i in u,form (f i) (SigmaProbes.sample Z i)=form (g i) (SigmaProbes.sample Z i)) :
    ∀ᶠ i in u,f i=g i := by
  have z : form (lift u f) Z=form (lift u g) Z := by
    rw [←lift_sample Z,form_lift,form_lift]
    exact mk_eq_mk.mpr e
  have d := determined m (tables l a) (tables l b) z
  have h : ∀ᶠ i in u,∀ j,f i j=g i j :=
    eventually_all.mpr fun j => mk_eq_mk.mp (congrFun d j)
  exact h.mono fun _ e => funext e

lemma same (m : LinearIndependent (Tables l) Z) {f g : ℕ → Duo I}
    (a : Small u N plain f) (b : Small u N plain g) (s t : ℕ → ℕ)
    (v : ∀ᶠ i in u,readAt (f i) (SigmaProbes.sample Z i) (s i) (t i))
    (w : ∀ᶠ i in u,readAt (g i) (SigmaProbes.sample Z i) (s i) (t i)) :
    ∀ᶠ i in u,f i=g i := by
  have h := v.and w
  exact ((identified m (a.map Prod.fst) (b.map Prod.fst)
    (h.mono fun _ e => e.1.1.trans e.2.1.symm)).and
    (identified m (a.map Prod.snd) (b.map Prod.snd)
      (h.mono fun _ e => e.1.2.trans e.2.2.symm))).mono fun _ e => Prod.ext e.1 e.2

#print axioms identified
#print axioms same
end
end SigmaRepeat
