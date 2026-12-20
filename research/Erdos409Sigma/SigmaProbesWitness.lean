import SigmaProbesCheck

/-! Failure of the rational test produces a single violating linear map on the ultrafield. -/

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

def readAll (t : Fin d → I → constants l) (i : ℕ) :=
  fun j => sample (coords l (t j)) i

lemma reject (m : LinearIndependent (constants l) Z)
    (t : Fin d → I → constants l) (c : I → constants l)
    (a : ¬Accept u B K (readAll t) (sample (coords l c))) :
    ∃ f : Endom l,(∀ i,Low u B (f (Z i))) ∧
      (∀ j,Low u B (f (form (coords l (t j)) Z))) ∧
      ¬Fit u B K (f (form (coords l c) Z)) := by
  have q := Ultrafilter.eventually_not.mpr a
  unfold Good at q
  push Not at q
  choose! Y b x e using fun i (h : ∃ z : I → ℚ,(∀ j,SigmaPackBox.small (B i) (z j)) ∧
    (∀ j,SigmaPackBox.small (B i) (form (readAll t i j) z)) ∧
    ¬controlled (B i) (K i) (form (sample (coords l c) i) z)) => h
  obtain ⟨f,g,w⟩ := mapping m (lift u Y)
  refine ⟨f,fun i => ?_,fun j => ?_,?_⟩
  · rw [g]
    exact (low_read _).mpr (q.mono fun n h => b n h i)
  · rw [w,←lift_sample (coords l (t j)),low_eval]
    exact q.mono fun n h => x n h j
  rw [w,←lift_sample (coords l c),form_lift,fit_read]
  exact Ultrafilter.eventually_not.mp (q.mono e)

#print axioms readAll
#print axioms reject
end
end SigmaProbes
