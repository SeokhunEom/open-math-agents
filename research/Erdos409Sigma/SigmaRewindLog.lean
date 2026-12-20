import SigmaRewindTrack
import SigmaRewindLengths

/-! A recurrence on a complete macroscopic subinterval contradicts the logarithmic estimate. -/

namespace SigmaRewind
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
variable {s : Series u N}

lemma limit {C : ℕ} (s : Series u N) {i : ℕ} (h : Chain (N i) (8*s.M i+8) (s.A i) (s.Q i))
    (z : p i≤5*s.M i) (t : d ≤ s.M i) (v : C ≤ N i) (f : ∀ k < s.M i,ok s c i (p i+k))
    (b : ∀ (L : ℕ) (a q : ℕ → ℕ) (c b : Fin (d+1) → ℚ),
      (∀ j ≤ L+d,a j ≤ N i^5 ∧ q j ≤ N i^5) →
      (∀ j ≤ L,(a j).Prime ∧ (q j).Prime ∧ C < a j ∧ C < q j) →
      (∀ j < L,a (j+1)*q (j+1)^2+1=(a j+1)*(q j^2+q j+1)) →
      Follows c a L → Follows b q L → L < C*size (N i)) :
    s.M i < C*size (N i) := by
  apply b _ (tail (s.A i) (p i)) (tail (s.Q i) (p i)) (read c i) (read c i)
  · intro j z
    obtain ⟨e,g,_,_,_,_,_,w⟩ := h.1 (p i+j) (by omega)
    exact ⟨(Nat.le_mul_of_pos_right _ (pow_pos g.pos _)).trans w,
      (Nat.le_self_pow (by decide : 2≠0) _).trans ((Nat.le_mul_of_pos_left _ e.pos).trans w)⟩
  · intro j z
    obtain ⟨e,g,_,_,_,a,q,_⟩ := h.1 (p i+j) (by omega)
    exact ⟨e,g,v.trans_lt a,v.trans_lt q⟩
  · intro j z
    simp only [tail,←add_assoc]
    exact h.2 _ (by omega)
  · intro j z
    simpa only [tail,atStep,←add_assoc] using (f j z).1
  intro j z
  simpa only [tail,atStep,←add_assoc] using (f j z).2

lemma breaks (h : Center s p 5) (c : Fin (d+1) → constants l) :
    ¬∀ᶠ i in u,∀ k < s.M i,ok s c i (p i+k) := by
  obtain ⟨C,_,a⟩ := SigmaRecurrence.logarithmic d
  have b : Tendsto (fun i => N i^5) u atTop :=
    tendsto_atTop_mono (fun i => Nat.le_self_pow (by decide : 5≠0) (N i)) l
  intro g
  obtain ⟨i,w,t,e,k,f,r,z⟩ := (s.good.and ((s.top.eventually (eventually_ge_atTop d)).and
    ((l.eventually (eventually_ge_atTop C)).and (h.and (g.and ((b.eventually a).and (s.long C))))))).exists
  exact z.not_gt (limit s w k.2 t e f r)

#print axioms limit
#print axioms breaks
end
end SigmaRewind
