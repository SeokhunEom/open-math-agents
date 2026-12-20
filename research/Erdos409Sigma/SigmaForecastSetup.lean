import SigmaProbesTransfer
import SigmaForecastMachine

/-! Pack all the data determining the rule into a single subpower list. -/

namespace SigmaForecast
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

variable [Fintype I]

structure Setup (l : Tendsto N u atTop) (B : ℕ → ℕ) (k : ℕ) (Z : I → U u)
    (C : ℕ → Machine I d) : Prop where
  listed : Small u N plain C
  box : ∀ i,(C i).box=B i
  bound : ∀ i,(C i).bound=width k N i
  ok : Tests l B (width k N) Z (fun i => (C i).probes)
  valid : Relations u N (tensor Z Z Z) (fun i => (C i).laws)
  one : form (lift u (fun i => (C i).one)) Z=1
  scalar : ∀ j,lift u (fun i => (C i).one) j∈constants l

lemma setup (l : Tendsto N u atTop) (m : LinearIndependent (constants l) Z)
    (s : ∀ j,Low u B (Z j)) (b : ∀ᶠ i in u,B i≤N i^5) (h : k≠0)
    (a : ∀ j,Z j∈small (rate_top l)) (g : inSpan l Z 1) (t : Small u N plain B) :
    ∃ d,∃ C : ℕ → Machine I d,Setup l B k Z C := by
  obtain ⟨d,R,r⟩ := universal l m s b h
  obtain ⟨V,v⟩ := kernel (Z:=tensor Z Z Z) l (fun j =>
    mul_mem (mul_mem (a _) (a _)) (a _))
  obtain ⟨c,f⟩ := expand g
  let C := fun i => (⟨B i,width k N i,sample (coords l c) i,R i,V i⟩ : Machine I d)
  refine ⟨d,C,?_,fun _ => rfl,fun _ => rfl,r,v,?_,?_⟩
  · have p : Small u N plain (width k N) := SigmaLookup.table u N plain fun n _ => Nat.nthRoot k n
    exact ((t.pair p).pair ((listed c).pair (r.small.pair v.1))).map
      fun s => Machine.mk s.1.1 s.1.2 s.2.1 s.2.2.1 s.2.2.2
  · change form (lift u (sample (coords l c))) Z=1
    rwa [lift_sample]
  change ∀ j,lift u (sample (coords l c)) j∈constants l
  rw [lift_sample]
  exact fun j => (c j).property

#print axioms Setup
#print axioms setup
end
end SigmaForecast
