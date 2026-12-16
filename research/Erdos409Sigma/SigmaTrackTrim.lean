import SigmaTrackCenter

/-! On a middle segment all recurrence inputs are bounded and the two recurrences hold. -/

namespace SigmaTrack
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
open SigmaWidePath (Track suffix SmallChain)
open SigmaCorrespondence (Linear Both)
open SigmaRecurrence (atStep Follows)
variable {A T : ℕ → ℕ → ℕ} {d e m n j : ℕ} {a q r b z M p k : ℕ → ℕ}
variable {c : Fin (d+1) → constants l} {v : ℤ}
variable {s : Series u N}

abbrev size (N : ℕ) := Nat.log 2 (N^5)+1

def tail (a : ℕ → ℕ) (m : ℕ) (j : ℕ) := a (m+j)

lemma limit {C : ℕ} (s : Series u N) {i : ℕ} (h : Good (N i) (s.M i) (s.A i) (s.Q i))
    (t : d ≤ s.M i) (v : C ≤ N i) (f : ∀ k < s.M i,ok s c i (s.M i+k))
    (b : ∀ (L : ℕ) (a q : ℕ → ℕ) (c b : Fin (d+1) → ℚ),
      (∀ j ≤ L+d,a j ≤ N i^5 ∧ q j ≤ N i^5) →
      (∀ j ≤ L,(a j).Prime ∧ (q j).Prime ∧ C < a j ∧ C < q j) →
      (∀ j < L,a (j+1)*q (j+1)^2+1=(a j+1)*(q j^2+q j+1)) →
      Follows c a L → Follows b q L → L < C*size (N i)) :
    s.M i < C*size (N i) := by
  apply b _ (tail (s.A i) (s.M i)) (tail (s.Q i) (s.M i)) (read c i) (read c i)
  · intro j z
    obtain ⟨e,g,_,_,_,_,_,w⟩ := h.1.1 (s.M i+j) (by omega)
    exact ⟨(Nat.le_mul_of_pos_right _ (pow_pos g.pos _)).trans w,
      (Nat.le_self_pow (by decide : 2≠0) _).trans ((Nat.le_mul_of_pos_left _ e.pos).trans w)⟩
  · intro j z
    obtain ⟨e,g,_,_,_,a,q,_⟩ := h.1.1 (s.M i+j) (by omega)
    exact ⟨e,g,v.trans_lt a,v.trans_lt q⟩
  · intro j z
    simp only [tail,←add_assoc]
    exact h.1.2 _ (by omega)
  · intro j z
    simpa only [tail,atStep,←add_assoc] using (f j z).1
  intro j z
  simpa only [tail,atStep,←add_assoc] using (f j z).2

#print axioms limit
end
end SigmaTrack
