import SigmaProbesRead
import SigmaProbesBound

/-! One rational test on an unknown form certifies its size at the actual tuple. -/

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


variable [Fintype I] {R : ℕ → Fin d → I → ℚ}

def Good (b k : ℕ) (r : Fin d → I → ℚ) (v : I → ℚ) :=
  ∀ z : I → ℚ,(∀ j,SigmaPackBox.small b (z j)) →
    (∀ j,SigmaPackBox.small b (form (r j) z)) → controlled b k (form v z)

def Accept (u : Ultrafilter ℕ) (B K : ℕ → ℕ)
    (R : ℕ → Fin d → I → ℚ) (f : ℕ → I → ℚ) :=
  ∀ᶠ i in u,Good (B i) (K i) (R i) (f i)

lemma low_eval {f z : ℕ → I → ℚ} :
    Low u B (form (lift u f) (lift u z)) ↔
      ∀ᶠ i in u,SigmaPackBox.small (B i) (form (f i) (z i)) := by
  rw [form_lift,low_read]

lemma passed {f : ℕ → I → ℚ} (h : Accept u B K R f)
    (s : ∀ j,Low u B (Z j)) (t : ∀ j,Low u B (form (lift u (fun i => R i j)) Z)) :
    Fit u B K (form (lift u f) Z) := by
  have a : ∀ᶠ i in u,∀ j,SigmaPackBox.small (B i) (form (R i j) (sample Z i)) := by
    apply eventually_all.mpr
    intro j
    apply (low_eval (f:=fun i => R i j) (z:=sample Z)).mp
    rw [lift_sample]
    exact t j
  rw [←lift_sample Z,form_lift,fit_read]
  filter_upwards [h,a,eventually_all.mpr s] with i g m n
  exact g _ n m

#print axioms Good
#print axioms Accept
#print axioms low_eval
#print axioms passed
end
end SigmaProbes
