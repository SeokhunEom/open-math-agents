import SigmaProbesWitness

/-! Small probes give a sample test with completeness on low values and soundness on all accepted ones. -/

namespace SigmaProbes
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


variable [Fintype I]

structure Tests (l : Tendsto N u atTop) (B K : ℕ → ℕ) (Z : I → U u)
    (R : ℕ → Fin d → I → ℚ) : Prop where
  small : Small u N plain R
  completeness : ∀ c : I → constants l,Low u B (form (coords l c) Z) →
    Accept u B K R (sample (coords l c))
  soundness : ∀ f,Accept u B K R f → Fit u B K (form (lift u f) Z)

theorem universal (l : Tendsto N u atTop) (m : LinearIndependent (constants l) Z)
    (s : ∀ j,Low u B (Z j)) (b : ∀ᶠ i in u,B i≤N i^5) (h : k≠0) :
    ∃ d,∃ R : ℕ → Fin d → I → ℚ,Tests l B (width k N) Z R := by
  obtain ⟨d,z,a,q⟩ := tests l Z h b
  choose t e using fun j => expand (a j).1
  refine ⟨d,readAll t,SigmaLookup.tuple (fun j => listed (t j)),?_,?_⟩
  · intro c r
    by_contra n
    obtain ⟨f,w,v,i⟩ := reject m t c n
    apply i
    exact q f w (fun j => by rw [←e j];exact v j) _ (sub c) r
  intro f r
  apply passed r s
  intro j
  change Low u B (form (lift u (sample (coords l (t j)))) Z)
  rw [lift_sample,e]
  exact (a j).2

#print axioms Tests
#print axioms universal
end
end SigmaProbes
