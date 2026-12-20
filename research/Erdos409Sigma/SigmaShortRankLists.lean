import SigmaShortRankPair

/-! Forgetting a label costs at most the product of the two list sizes. -/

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

lemma join_lists (C : Finset J) (V : J → Finset T) {n : ℕ}
    (c : C.card^(k*2)≤n) (v : ∀ j∈C,(V j).card^(k*2)≤n) (p : 0<n) :
    (C.biUnion V).card^k≤n := by
  by_cases a : C.Nonempty
  · obtain ⟨j,m,h⟩ := exists_max_image C (fun i => (V i).card) a
    have b : (C.biUnion V).card ≤ C.card*(V j).card :=
      card_biUnion_le.trans (by
        simpa only [sum_const,smul_eq_mul] using sum_le_sum h)
    apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
    rw [←pow_mul,sq n]
    exact (Nat.pow_le_pow_left b _).trans (by rw [mul_pow];exact Nat.mul_le_mul c (v j m))
  have t : C.biUnion V=∅ := by simp [not_nonempty_iff_eq_empty.mp a]
  rw [t,card_empty]
  exact (Nat.pow_le_pow_left (by decide : 0≤1) k).trans (by rw [one_pow];omega)

lemma forget (h : Short (k*2) u N c) {f : ℕ → T} (v : Small u N c f) :
    Short k u N f := by
  obtain ⟨C,x,y⟩ := h
  obtain ⟨V,t,s⟩ := v (k*2)
  refine ⟨fun n => (C n).biUnion (V n),?_,?_⟩
  · filter_upwards [x,t,eventually_gt_atTop 0] with n w e p
    exact join_lists _ _ w (fun j _ => e j) p
  exact (y.and s).mono fun _ m => mem_biUnion.mpr ⟨_,m.1,m.2⟩

#print axioms join_lists
#print axioms forget
end
end SigmaShortRank
