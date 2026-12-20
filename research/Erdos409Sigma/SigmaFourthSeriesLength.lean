import SigmaFourthSeriesContinue
import SigmaFourthSeriesCover

/-! Bound the central length by a constant times the logarithm using the recurrence over the rationals. -/

namespace SigmaFourthSeries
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
open SigmaFourthCap (Track scope)
open SigmaWidePath (suffix)
open SigmaTrack (read read_iff atZ Interior word word_suffix size tail failure avoids encode)
open SigmaCorrespondence (Linear)
open SigmaControlled (Both)
open SigmaRecurrence (atStep Follows)
variable {A T : ℕ → ℕ → ℕ} {d e m n j α β : ℕ} {a q r b z M p k : ℕ → ℕ}
variable {c : Fin (d+1) → constants l} {v : ℤ}

lemma limit {C : ℕ} (s : Series α β u N) {i : ℕ} (h : Good α β (N i) (s.M i) (s.A i) (s.Q i))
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

theorem Series.logarithmic (s : Series α β u N) (l : Tendsto N u atTop) :
    ∃ C : ℕ,∀ᶠ i in u,s.M i < C * size (N i) := by
  obtain ⟨d,c,h⟩ := s.recurrence l
  obtain ⟨C,_,a⟩ := SigmaRecurrence.logarithmic d
  have b : Tendsto (fun i => N i^5) u atTop :=
    tendsto_atTop_mono (fun i => Nat.le_self_pow (by decide : 5≠0) (N i)) l
  refine ⟨C,?_⟩
  filter_upwards [s.good,s.long.eventually (eventually_ge_atTop d),
    l.eventually (eventually_ge_atTop C),h,b.eventually a] with i k g e t r
  exact limit s k g e t r

#print axioms limit
#print axioms Series.logarithmic
end
end SigmaFourthSeries
