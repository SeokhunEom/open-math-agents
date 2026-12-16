import SigmaSavingObstruction

/-! Transfer an integral affine equation and a recurrence to the field of sequences. -/

namespace SigmaSaving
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
open SigmaUltralog (N Z N_add N_mul)
open SigmaRank (nextVal Run)
variable {u : Ultrafilter ℕ} {A I R : Type} {m : ℕ}

lemma sum_lift [Fintype R] (u : Ultrafilter ℕ) (x : ℕ → R → ℕ) :
    N u (fun n => ∑ i,x n i) = ∑ i,Z u x i := by
  unfold Z N
  rw [←map_sum]
  apply congrArg (liftQ u)
  funext n
  simp only [Nat.cast_sum,Finset.sum_apply]

lemma lift_one (u : Ultrafilter ℕ) : N u (fun _ => 1) = 1 := by
  unfold N
  simp only [Nat.cast_one]
  exact map_one (liftQ u)

lemma lift_affine [Fintype R] (u : Ultrafilter ℕ) {Q B X z : ℕ → ℕ}
    {c q : ℕ → R → ℕ} (e : ∀ n,Q n*z n = B n+X n+∑ i,c n i*q n i) :
    N u Q * N u z = N u B + N u X + ∑ i,Z u c i * Z u q i := by
  rw [←N_mul,funext e,N_add,N_add,sum_lift]
  simp only [Z,N_mul]

lemma lift_next (u : Ultrafilter ℕ) {q a y b : ℕ → ℕ}
    (e : ∀ n,b n*y n^2 = nextVal (q n) (a n)) :
    N u b * N u y^2 = nextVal (N u q) (N u a) := by
  rw [← SigmaRank.eval_state,funext e]
  simp only [nextVal,sq,N_mul,N_add,lift_one]

lemma shift_back {s : A → U u} {B : ℕ → ℕ}
    (h : N u (fun n => B n+1) ∈ Hull s) : N u B ∈ Hull s := by
  rw [N_add,lift_one] at h
  simpa only [add_sub_cancel_right] using sub_mem h (one_mem _)

#print axioms sum_lift
#print axioms lift_one
#print axioms lift_affine
#print axioms lift_next
#print axioms shift_back
end
end SigmaSaving
