import SigmaStripCover

/-! Families covered at any one of four columns, uniformly in the level. Small exceptional sets are allowed. -/

namespace SigmaStripCover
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
open SigmaStrip (Probe complexity Pass)
open SigmaStripSample (Spread)
open SigmaGenericPair (Diffuse)
open SigmaSieve (Chain)

variable {n m d b e k w : ℕ} {E F : Finset Pair} {V W : Set Pair}
variable {X Y : Set ℕ} {u : Ultrafilter ℕ} {N q a : ℕ → ℕ} {Q A : ℕ → ℕ → ℕ}

def Mark (E : Finset Pair) (V : Set Pair) (q a : ℕ) :=
  (q,a)∈E ∨ (q,a)∈V ∨ (a,q)∈V

def Cheap (N : ℕ → ℕ) (Q A : ℕ → ℕ → ℕ) (X : Set ℕ) :=
  ∃ d : ℕ,∀ᶠ n : ℕ in atTop,
    ∃ (E : Finset Pair) (V : Set Pair), E.card^50 ≤ d*n^49 ∧ Narrow n d V ∧
      ∀ i∈X,N i=n → ∃ j≤3,Mark E V (Q j i) (A j i)

lemma Mark.more {i j : ℕ} (h : Mark E V i j) (e : E ⊆ F) (v : V ⊆ W) : Mark F W i j :=
  h.imp (fun b => e b) (Or.imp (fun b => v b) (fun b => v b))

lemma Cheap.mono (h : Cheap N Q A X) (s : Y ⊆ X) : Cheap N Q A Y := by
  obtain ⟨d,k⟩ := h
  refine ⟨d,?_⟩
  filter_upwards [k] with n e
  obtain ⟨E,V,b,g,r⟩ := e
  exact ⟨E,V,b,g,fun i hi => r i (s hi)⟩

lemma Cheap.low (N : ℕ → ℕ) (Q A : ℕ → ℕ → ℕ) (m : ℕ) :
    Cheap N Q A {i | ¬ m≤ N i} := by
  refine ⟨1,?_⟩
  filter_upwards [eventually_ge_atTop m] with n g
  exact ⟨∅,∅,by simp,empty n 1,fun i h e => False.elim (h (e ▸ g))⟩

lemma Cheap.emptySet (N : ℕ → ℕ) (Q A : ℕ → ℕ → ℕ) : Cheap N Q A ∅ :=
  (Cheap.low N Q A 0).mono (Set.empty_subset _)

lemma exception (c : E.card^50≤ d*n^49) (p : F.card^50≤ e*n^49) :
    (E ∪ F).card^50 ≤ 2^50*(d+e)*n^49 := by
  have w : (E ∪ F).card ≤ 2*max E.card F.card := by
    apply (card_union_le ..).trans
    omega
  apply (Nat.pow_le_pow_left w 50).trans
  rw [mul_pow,mul_assoc]
  apply Nat.mul_le_mul_left
  rcases le_total E.card F.card with h|h
  · rw [max_eq_right h]
    exact p.trans (Nat.mul_le_mul_right _ (Nat.le_add_left ..))
  rw [max_eq_left h]
  exact c.trans (Nat.mul_le_mul_right _ (Nat.le_add_right ..))

theorem Cheap.union (p : Cheap N Q A X) (q : Cheap N Q A Y) : Cheap N Q A (X ∪ Y) := by
  obtain ⟨d,h⟩ := p
  obtain ⟨e,g⟩ := q
  refine ⟨2^50*(d+e),?_⟩
  filter_upwards [h,g,eventually_gt_atTop 0] with n a b np
  obtain ⟨E,V,c,m,r⟩ := a
  obtain ⟨F,W,t,l,s⟩ := b
  refine ⟨E ∪ F,V ∪ W,exception c t,(m.join l np).larger np
    (Nat.le_mul_of_pos_left _ (by positivity)),?_⟩
  rintro i (z|z) eq
  · obtain ⟨j,y,u⟩ := r i z eq
    exact ⟨j,y,u.more subset_union_left Set.subset_union_left⟩
  obtain ⟨j,y,u⟩ := s i z eq
  exact ⟨j,y,u.more subset_union_right Set.subset_union_right⟩

#print axioms Mark.more
#print axioms Cheap.mono
#print axioms Cheap.low
#print axioms Cheap.emptySet
#print axioms exception
#print axioms Cheap.union
end
end SigmaStripCover
