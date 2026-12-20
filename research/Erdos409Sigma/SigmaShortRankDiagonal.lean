import SigmaShortRankLists

/-! A witness from every power of the list budget admits a single subpower selection. -/

namespace SigmaShortRank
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
open SigmaLinear hiding rational
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
open SigmaTables (constants plain)
open SigmaWidePath (Tables)
variable {I J T B : Type} {c : ℕ → J} {b : ℕ → B} {d k m r : ℕ}
variable {z : T → U u} {x : I → U u} {S : Set (U u)}

lemma diagonal (l : Tendsto N u atTop) (f : ℕ → ℕ → T)
    (h : ∀ k,Short (k*2) u N (f k))
    (P : ℕ → T → Prop) (g : ∀ k,∀ᶠ i in u,P i (f k i)) :
    ∃ y : ℕ → T,Small u N plain y ∧ ∀ᶠ i in u,P i (y i) := by
  choose C hc a using h
  let V (i : ℕ) := (range (Nat.log 2 (N i)+1)).filter fun j =>
    (C j (N i)).card^(j*2)≤N i ∧ f j i∈C j (N i) ∧ P i (f j i)
  let t (i : ℕ) := if m : (V i).Nonempty then (V i).max' m else 0
  have e (k : ℕ) : ∀ᶠ i in u,k≤t i ∧ t i∈V i := by
    filter_upwards [l.eventually (eventually_ge_atTop (2^k)),l.eventually (hc k),
      a k,g k] with i b c d p
    have m : k∈V i := mem_filter.mpr ⟨mem_range.mpr
      (Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by decide) b)),c,d,p⟩
    have n : (V i).Nonempty := ⟨_,m⟩
    rw [show t i=(V i).max' n by simp [t,n]]
    exact ⟨le_max' _ _ m,max'_mem _ _⟩
  refine ⟨fun i => f (t i) i,?_,(e 0).mono fun _ h => (mem_filter.mp h.2).2.2.2⟩
  intro k
  let W (n : ℕ) := (range (Nat.log 2 n+1)).filter fun j => (C j n).card^(k*2)≤n
  refine ⟨fun n _ => (W n).biUnion fun j => C j n,?_,?_⟩
  · filter_upwards [SigmaTables.log_tables 1 0 (k*2),eventually_gt_atTop 0] with n b p
    intro _
    apply join_lists _ _ _ (fun j h => (mem_filter.mp h).2) p
    apply (Nat.pow_le_pow_left (card_filter_le _ _) _).trans
    simpa using b
  filter_upwards [e k] with i b
  obtain ⟨w,d,m,_⟩ := mem_filter.mp b.2
  refine mem_biUnion.mpr ⟨t i,mem_filter.mpr ⟨w,?_⟩,m⟩
  exact (Nat.pow_le_pow_right (card_pos.mpr ⟨_,m⟩) (Nat.mul_le_mul_right 2 b.1)).trans d

#print axioms diagonal
end
end SigmaShortRank
