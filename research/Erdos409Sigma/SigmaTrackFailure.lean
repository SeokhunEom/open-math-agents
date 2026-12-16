import SigmaTrackSegments

/-! A first failure unseen at every fixed nonnegative offset must be arbitrarily far to the right. -/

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

lemma failure {R : ℕ → ℕ → Prop} (h : ∀ k : ℕ,∀ᶠ i in u,R i (M i+k))
    (g : ¬∀ᶠ i in u,∀ k < M i,R i (M i+k)) :
    ∃ p,Interior M p u ∧ (∀ᶠ i in u,¬R i (p i)) ∧
      ∀ v : ℤ,v < 0 → ∀ᶠ i in u,R i (atZ p v i) := by
  have e : ∀ᶠ i in u,∃ k,k < M i ∧ ¬R i (M i+k) := by
    filter_upwards [Ultrafilter.eventually_not.mpr g] with i b
    push Not at b
    exact b
  have j (i : ℕ) (a : ∃ k,k < M i ∧ ¬R i (M i+k)) :
      ∃ k,k < M i ∧ ¬R i (M i+k) ∧ ∀ m < k,R i (M i+m) := by
    obtain ⟨l,r⟩ := Nat.find_spec a
    exact ⟨_,l,r,fun m t => Classical.byContradiction fun b => Nat.find_min a t ⟨t.trans l,b⟩⟩
  choose! k a b c using j
  refine ⟨fun i => M i+k i,e.mono (fun i w => ⟨by dsimp;omega,by dsimp;have := a i w;omega⟩),
    e.mono b,?_⟩
  intro v s
  have r : ∀ᶠ i in u,∀ m∈range (v.natAbs+1),R i (M i+m) :=
    by rw [eventually_all_finset];exact fun m _ => h m
  filter_upwards [e,r] with i d z
  have x : v.natAbs < k i := lt_of_not_ge fun q => b i d (z _ (mem_range.mpr (by omega)))
  unfold atZ
  rw [show ((↑(M i+k i) : ℤ)+v).toNat=M i+(k i-v.natAbs) by omega]
  exact c i d _ (by omega)

#print axioms failure
end
end SigmaTrack
