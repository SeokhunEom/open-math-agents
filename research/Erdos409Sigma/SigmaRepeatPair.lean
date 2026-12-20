import SigmaRepeatInterval
import SigmaRepeatTranslate

/-! A matching program encodes the later basis by a listed rational matrix. -/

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

def Returns (u : Ultrafilter ℕ) (N : ℕ → ℕ) (A Q : ℕ → ℕ → ℕ) :=
  ∀ {X : Type} (c : ℕ → X),Small u N plain c →
    ∀ P : ℕ → Prop,(∀ᶠ i in u,P i) →
    ∃ h r : ℕ → ℕ,Dash u N h ∧
      ∀ᶠ i in u,0<h i ∧ P (r i) ∧ c (r i)=c i ∧ N (r i)=N i ∧
        ∀ j,A (r i) j=A i (j+h i) ∧ Q (r i) j=Q i (j+h i)

variable [Fintype I]

def Paired (N : ℕ → ℕ) (A Q : ℕ → ℕ → ℕ) (Z : I → U u) (D : ℕ → ℕ → Duo I)
    (k : ℕ) (h r : ℕ → ℕ) :=
  ∀ᶠ i in u,0<h i ∧ ∀ j : ℕ,j^(k+1)≤N i →
    readAt (D i j) (SigmaProbes.sample Z (r i)) (A i (j+h i)) (Q i (j+h i))

lemma Seed.pair (g : Seed l A Q Z D tags b₀ k) (s : Returns u N A Q) :
    ∃ (h r : ℕ → ℕ) (C : ℕ → I → Vec I),Dash u N h ∧ Paired N A Q Z D k h r ∧
      Small u N plain C ∧
      ∀ᶠ i in u,(fun j => form (C i j) (SigmaProbes.sample Z i))=SigmaProbes.sample Z (r i) := by
  obtain ⟨h,r,d,e⟩ := s _ g.listed _ g.works
  let C := fun i => matrix tags (D i) (b₀ i) (h i)
  have y : Small u N plain C :=
    (g.listed.pair (d.small l)).map fun x => matrix tags x.1.1 x.1.2 x.2
  refine ⟨h,r,C,d,?_,y,?_⟩
  · filter_upwards [e] with i v
    obtain ⟨p,⟨_,a⟩,q,z,w⟩ := v
    rw [(Prod.mk.inj q).1,z] at a
    exact ⟨p,fun j t => by rw [←(w j).1,←(w j).2];exact a j t⟩
  have t : ∀ᶠ i in u,∀ j,(b₀ i j+h i)^(k+1)≤N i :=
    eventually_all.mpr fun j => (g.early j).add d l (k+1)
  filter_upwards [e,g.works,t] with i v a b
  obtain ⟨_,⟨x,_⟩,q,_,w⟩ := v
  rw [(Prod.mk.inj q).2] at x
  exact translate a.1 x w (fun j => a.2 _ (b j))

#print axioms Seed.pair
end
end SigmaRepeat
