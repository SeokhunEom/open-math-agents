import SigmaRepeatAll
import SigmaRepeatMatch

/-! In a recurrent family one fixed finite dimension gives matrix evolution for every short length. -/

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

def Pattern (I : Type) [Fintype I] (a q : ℕ → ℕ) (h m : ℕ) :=
  ∃ (d : ℕ → Duo I) (C : I → Vec I) (z : Vec I),
    (∀ j ≤ m,readAt (d j) z (a j) (q j)) ∧
    ∀ j ≤ m,d (j+h)=applyRows (d j) C

theorem pattern (st : Album u N A Q) (s : Returns u N A Q) :
    ∃ (I : Type) (_ : Fintype I) (h : ℕ → ℕ),
      Dash u N h ∧ (∀ᶠ i in u,0<h i) ∧
      ∀ m,Dash u N m → ∀ᶠ i in u,Pattern I (A i) (Q i) (h i) (m i) := by
  obtain ⟨I,i,Z,D,t,b,k,g⟩ := seed st st.top
  obtain ⟨h,r,C,d,p,c,y⟩ := g.pair s
  refine ⟨I,i,h,d,p.mono fun _ e => e.1,?_⟩
  intro m a
  have v := allShort (S:=fun i j => D i (j+h i)=applyRows (D i j) (C i))
    (fun _ w => g.matchAt d p c y w) a
  filter_upwards [g.works,v,a (k+1)] with j e q w
  exact ⟨D j,C j,SigmaProbes.sample Z j,fun n b => e.2 n
    ((Nat.pow_le_pow_left b _).trans w),q⟩

#print axioms pattern
end
end SigmaRepeat
