import SigmaRangeProgram

/-! Each chosen basis value is either one or a named entry in the original arrays. -/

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

def pick (a q : ℕ → ℕ) (t : Option Bool) (v : ℕ) : ℚ :=
  match t with
  | none => 1
  | some true => a v
  | some false => q v

lemma label (L : Tendsto N u atTop) (e : x∈SigmaRange.rows A Q L) :
    ∃ (t : Option Bool) (b : ℕ → ℕ),Dash u N b ∧
      ∀ᶠ i in u,x.rep i=pick (A i) (Q i) t (b i) := by
  rcases e with rfl|⟨b,d,_,rfl|rfl⟩
  · refine ⟨none,0,SigmaRange.const L 0,?_⟩
    rw [←map_one (liftQ u)]
    exact eventually_rep_mk u (fun _ => (1:ℚ))
  · exact ⟨some true,b,d,eventually_rep_mk u (fun i => (A i (b i):ℚ))⟩
  exact ⟨some false,b,d,eventually_rep_mk u (fun i => (Q i (b i):ℚ))⟩

lemma codes [Fintype I] (h : Frame A Q l Z) :
    ∃ (t : I → Option Bool) (b : ℕ → I → ℕ),
      (∀ j,Dash u N (fun i => b i j)) ∧ Small u N plain b ∧
      ∀ᶠ i in u,∀ j,SigmaProbes.sample Z i j=pick (A i) (Q i) (t j) (b i j) := by
  choose t c d e using fun j => label l (h.holds j)
  exact ⟨t,fun i j => c j i,d,tuple fun j => (d j).small l,eventually_all.mpr e⟩

#print axioms label
#print axioms codes
end
end SigmaRepeat
