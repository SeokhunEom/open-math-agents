import SigmaOrderedWindow

/-! The sliced integer array yields the same selected coordinates after taking the ultraproduct. -/

namespace SigmaOrdered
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
open SigmaSaving (Box Boxes Flow balance)
open SigmaUltralog (Z N N_add)
variable {A I J T : Type} {D₀ h : ℕ} {u : Ultrafilter ℕ}
variable {M B : ℕ → ℕ} {X r z : ℕ → I → ℕ} {q a y b : ℕ → J → ℕ}
variable {W : Set (Index Unit I J)}

abbrev trim (x : ℕ → A → ℕ) (S : Set A) (n : ℕ) := slice (x n) S
abbrev constant (B : ℕ → ℕ) (n : ℕ) := anchor (B n)
abbrev anchorField {E : Type} (B : E) (_ : Unit) := B
abbrev chosen (u : Ultrafilter ℕ) (B : ℕ → ℕ) (X : ℕ → I → ℕ)
    (q : ℕ → J → ℕ) (W : Set (Index Unit I J)) :=
  frame (anchorField (N u B)) (Z u X) (Z u q) W

variable (e : ∀ n,Window D₀ h (M n) (B n) (X n) (r n) (z n) (q n) (a n) (y n) (b n))
include e

lemma boxes (u : Ultrafilter ℕ) (W : Set (Index Unit I J)) :
    Boxes u M (fun _ => 1) (trim (constant B) (Params W))
      (trim X (Roots W)) (trim r (Roots W)) (trim z (Roots W))
      (trim q (Steps W)) (trim a (Steps W)) (trim y (Steps W)) (trim b (Steps W)) :=
  .of_forall fun n => subbox (e n).box _ _ _

lemma sizes (l : Tendsto M u atTop) (W : Set (Index Unit I J)) :
    ∀ i,chosen u B X q W i ∈ small (rate_top l) := by
  rintro (p|i|j)
  · exact SigmaSieve.moderate (U₀:=M) (m:=5) (rate_top l) (z:=B)
      (fun n => (e n).box.par ()) (fun n => (e n).bound)
  · exact SigmaSieve.moderate (U₀:=M) (m:=5) (rate_top l) (z:=fun n => X n i.val)
      (fun n => (e n).box.state i.val) (fun n => (e n).cap i.val)
  exact SigmaSieve.moderate (U₀:=M) (m:=5) (rate_top l) (z:=fun n => q n j.val)
    (fun n => ((e n).box.step j.val).xp) (fun n => ((e n).box.step j.val).x_cap)

lemma offset (u : Ultrafilter ℕ) (i : I) : Z u z i = Z u X i - N u B := by
  have c : (fun n => X n i) = fun n => z n i + B n := funext (fun n => (e n).eq i)
  unfold Z
  rw [c,N_add,add_sub_cancel_right]

#print axioms boxes
#print axioms sizes
#print axioms offset
end
end SigmaOrdered
