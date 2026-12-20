import SigmaRewindSeries

/-! Interior segment lengths are listed, and the least failure after a long valid prefix tends to infinity. -/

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

lemma Series.distance (s : Series u N) (h : ∀ᶠ i in u,b i ≤ s.M i) :
    Small u N plain b := by
  intro k
  refine ⟨fun n _ => range (Nat.nthRoot (k+1) n),?_,?_⟩
  · filter_upwards [eventually_ge_atTop 1] with n g _
    rw [card_range]
    have t : 1 ≤ Nat.nthRoot (k+1) n :=
      (Nat.le_nthRoot_iff (Nat.succ_ne_zero k)).mpr (by simpa using g)
    exact (Nat.pow_le_pow_right t (Nat.le_succ k)).trans
      (Nat.pow_nthRoot_le (.inl (Nat.succ_ne_zero k)))
  filter_upwards [s.short (k+1),h] with i a z
  exact mem_range.mpr (lt_of_le_of_lt z ((Nat.le_nthRoot_iff (Nat.succ_ne_zero k)).mpr a))

lemma first_after {R : ℕ → ℕ → Prop} (h : ∀ k : ℕ,∀ᶠ i in u,R i (M i+k))
    (g : ¬∀ᶠ i in u,∀ k < q i,R i (M i+k)) :
    ∃ k : ℕ → ℕ,Tendsto k u atTop ∧ (∀ᶠ i in u,k i < q i ∧ ¬R i (M i+k i) ∧ ∀ m < k i,R i (M i+m)) := by
  have e : ∀ᶠ i in u,∃ k,k < q i ∧ ¬R i (M i+k) := by
    filter_upwards [Ultrafilter.eventually_not.mpr g] with i b
    push Not at b
    exact b
  have j (i : ℕ) (a : ∃ k,k < q i ∧ ¬R i (M i+k)) :
      ∃ k,k < q i ∧ ¬R i (M i+k) ∧ ∀ m < k,R i (M i+m) := by
    obtain ⟨l,r⟩ := Nat.find_spec a
    exact ⟨_,l,r,fun m t => Classical.byContradiction fun b => Nat.find_min a t ⟨t.trans l,b⟩⟩
  choose! k a b c using j
  refine ⟨k,tendsto_atTop.2 ?_,e.mono fun i p => ⟨a i p,b i p,c i p⟩⟩
  intro t
  have r : ∀ᶠ i in u,∀ m∈range t,R i (M i+m) :=
    by rw [eventually_all_finset];exact fun m _ => h m
  filter_upwards [r,e] with i u v
  exact le_of_not_gt fun s => b i v (u _ (mem_range.mpr s))

#print axioms Series.distance
#print axioms first_after
end
end SigmaRewind
