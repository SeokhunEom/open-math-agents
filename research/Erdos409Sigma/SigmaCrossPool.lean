import SigmaCrossChoice
import SigmaCrossGraphList

/-! A common list of prime pairs hits all rigid paths at one of the first two positions. -/

namespace SigmaCross
noncomputable section
open Filter Finset
open scoped Classical
open SigmaSieve (Next Chain)
open SigmaTall (limit limit_spec high high_spec high_le)
variable {e d m n N M i j a q r b B x z h : ℕ}
variable {A Q : ℕ → ℕ} {S T : Finset ℕ}
open Polynomial
open SigmaRigidPaths (Seen Matches charts)
open SigmaTurning (Frame total)
variable {P : ℚ[X]} {Z : ℕ → Frame} {L : Finset (ℕ → Frame)}

def pool (e N : ℕ) (L : Finset (ℕ → Frame)) := L.biUnion fun Z =>
  graph e N (charts Z 0).2 ∪ graph e N (charts Z 1).2

lemma pool_bound (v : 24≤e) (p : 0<N) (a : charts_ok e N 2) (b : charts_ok e N 3)
    (r : 4^(32*e)≤N) (d : L.card^(32*e)≤N) :
    (pool e N L).card^(32*e)≤N^(32*e-1) := by
  rw [show 32*e=16*(2*e) by omega] at r d ⊢
  apply SigmaTall.absorb (n:=1) (by omega) p d r
  apply card_biUnion_le_card_mul
  intro Z _
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add (graph_bound a b _) (graph_bound a b _)).trans
  omega

lemma pool_mem (w : d<e) (m : Seen N 3 L Q A)
    (c : ∀ i≤1,Edge d e N (Q i) (A i) (Q (i+1)) (A (i+1))) :
    ∃ i≤1,(Q i,A i)∈pool e N L := by
  obtain ⟨Z,l,t⟩ := m
  obtain ⟨i,b,g,k⟩ := chart_choice w t c
  have u := (c i b).1.src
  have f : (Q i,A i)∈graph e N (charts Z i).2 :=
    mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le u.base),
      mem_range.mpr (Nat.lt_succ_of_le u.other)⟩,g.2,SigmaCofactor.evaluate t b g,k⟩
  refine ⟨i,b,mem_biUnion.mpr ⟨Z,l,?_⟩⟩
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
  · exact mem_union_left _ f
  exact mem_union_right _ f

#print axioms pool_bound
#print axioms pool_mem
end
end SigmaCross
