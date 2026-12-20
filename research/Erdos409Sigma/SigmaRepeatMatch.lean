import SigmaRepeatIdentify
import SigmaRepeatPair

/-! Two matching programs give an exact matrix identity for all short variable offsets. -/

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

variable [Fintype I] {C : ℕ → I → Vec I} {h : ℕ → ℕ}

def applyRows (d : Duo I) (c : I → Vec I) : Duo I :=
  (combine d.1 c,combine d.2 c)

lemma Seed.matchAt (g : Seed l A Q Z D tags b₀ k) (d : Dash u N h)
    (p : Paired N A Q Z D k h r) (t : Small u N plain C)
    (y : ∀ᶠ i in u,(fun j => form (C i j) (SigmaProbes.sample Z i))=SigmaProbes.sample Z (r i))
    (a : Dash u N b) :
    ∀ᶠ i in u,D i (b i+h i)=applyRows (D i (b i)) (C i) := by
  have m := g.listed.map Prod.fst
  have u₁ : Small u N plain (fun i => D i (b i+h i)) :=
    (m.pair ((a.add d l).small l)).map fun x => x.1 x.2
  have u₂ : Small u N plain (fun i => applyRows (D i (b i)) (C i)) :=
    ((m.pair (a.small l)).pair t).map fun x => applyRows (x.1.1 x.1.2) x.2
  apply same g.free u₁ u₂ (fun i => A i (b i+h i)) (fun i => Q i (b i+h i))
  · filter_upwards [g.works,a.add d l (k+1)] with i e v
    exact e.2 _ v
  filter_upwards [p,y,a (k+1)] with i e v j
  unfold applyRows readAt
  simp only [SigmaProbes.compose,v]
  exact e.2 _ j

#print axioms Seed.matchAt
end
end SigmaRepeat
