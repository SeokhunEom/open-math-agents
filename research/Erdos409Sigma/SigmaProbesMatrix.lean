import SigmaProbesUniversal
import SigmaProbesRestrict

/-! A finite matrix of coefficients composes with a row sampled at arbitrary listed inputs. -/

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

variable {L : Type} [CommRing L]

def combine (x : I → L) (C : I → J → L) (j : J) := form x (fun i => C i j)

lemma combine_mem (l : Tendsto N u atTop) {x : I → U u} {C : I → J → U u}
    (a : ∀ i,x i∈Tables l) (b : ∀ i j,C i j∈Tables l) (j : J) :
    combine x C j∈Tables l := sum_mem fun i _ => mul_mem (a i) (b i j)

lemma compose [Fintype J] (x : I → L) (C : I → J → L) (z : J → L) :
    form (combine x C) z = form x (fun i => form (C i) z) := by
  simp only [form,combine,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

lemma combine_lift (x : ℕ → I → ℚ) (C : ℕ → I → J → ℚ) :
    combine (lift u x) (fun i => lift u (fun t => C t i)) =
      lift u (fun t => combine (x t) (C t)) := by
  funext j
  exact form_lift (u:=u) (fun t i => C t i j) x

lemma zero_iff (v : LinearIndependent (Tables l) Z) {x : I → U u}
    (b : ∀ j,x j∈Tables l) :
    form x Z=0 ↔ ∀ j,x j=0 := by
  have e : form (0:I → U u) Z=0 := by simp [form]
  constructor
  · intro t
    exact fun j => congrFun (determined v b (y:=0) (fun _ => zero_mem _) (t.trans e.symm)) j
  intro a
  simpa only [show x=0 from funext a] using e

#print axioms combine_mem
#print axioms compose
#print axioms combine_lift
#print axioms zero_iff
end
end SigmaProbes
