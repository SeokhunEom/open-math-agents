import SigmaRangePower
import SigmaRepeatCodes

/-! Over a fixed power of the level all positions use the same program and basis. -/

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

structure Seed (l : Tendsto N u atTop) (A Q : ℕ → ℕ → ℕ)
    (Z : I → U u) (D : ℕ → ℕ → Duo I) (tags : I → Option Bool)
    (b₀ : ℕ → I → ℕ) (k : ℕ) [Fintype I] : Prop where
  free : LinearIndependent (Tables l) Z
  early : ∀ j,Dash u N (fun i => b₀ i j)
  listed : Small u N plain (fun i => (D i,b₀ i))
  works : ∀ᶠ i in u,
    (∀ j,SigmaProbes.sample Z i j=pick (A i) (Q i) (tags j) (b₀ i j)) ∧
    ∀ j : ℕ,j^(k+1)≤N i → readAt (D i j) (SigmaProbes.sample Z i) (A i j) (Q i j)

theorem seed (z : Album u N A Q) (L : Tendsto N u atTop) :
    ∃ (I : Type) (_ : Fintype I) (Z : I → U u),∃ D tags b₀ k,Seed L A Q Z D tags b₀ k := by
  obtain ⟨I,i,Z,D,f,g⟩ := z.program L
  obtain ⟨t,b,e,r,v⟩ := codes f
  have w := g 0 (SigmaRange.const L 0)
  obtain ⟨k,y⟩ := SigmaRange.power (T:=fun i j =>
    readAt (D i j) (SigmaProbes.sample Z i) (A i j) (Q i j)) L
      (fun _ h => (g _ h).works)
  exact ⟨I,i,Z,D,t,b,k,w.free,e,w.small.pair r,v.and y⟩

#print axioms seed
end
end SigmaRepeat
