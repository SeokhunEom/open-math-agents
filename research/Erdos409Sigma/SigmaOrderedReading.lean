import SigmaOrderedRank

/-! Read an arbitrary tuple of differences, allowing zero, any input prime, its cofactor and its state as endpoints. -/

namespace SigmaOrdered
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
open SigmaUltralog (Z N)
open SigmaRank (Run Tag Difference readAt)
open SigmaSaving (starts first initial input output atStep)
variable {I : Type} {D₀ h m M B : ℕ} {q a : ℕ → ℕ}

structure Short (D₀ h m M B : ℕ) (q a : ℕ → ℕ) : Prop where
  run : Run m M q a
  left : 0 < B
  right : B < initial q a
  diameter : (initial q a-B)^h*M ≤ (q 0*M^D₀)^h

abbrev Tags (D₀ m : ℕ) := Fin (D₀+1) → Difference m
def observe (q a : ℕ → ℕ) (t : Tags D₀ m) (j : Fin (D₀+1)) : ℚ :=
  (readAt q a (t j).1:ℚ) - readAt q a (t j).2

lemma as_window [Nonempty I] {q a : I → ℕ → ℕ} (e : ∀ i,Short D₀ h m M B (q i) (a i)) :
    Window D₀ h M B (fun i => initial (q i) (a i)) (fun i => q i 0)
      (fun i => initial (q i) (a i) - B) (fun j : SigmaSaving.Steps I m => q (ofLex j).1 (ofLex j).2)
      (fun j => a (ofLex j).1 (ofLex j).2) (fun j => q (ofLex j).1 ((ofLex j).2.val+1))
      (fun j => a (ofLex j).1 ((ofLex j).2.val+1)) := by
  obtain ⟨k⟩ := ‹Nonempty I›
  refine ⟨⟨one_pos,(e k).run.mp,fun _ => (e k).left,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_⟩
  · exact fun i => (e i).run.init.px
  · exact fun i => (e i).run.init.low
  · exact fun i => ⟨_,(e i).run.init.ap,rfl⟩
  · exact fun i => Nat.sub_pos_of_lt (e i).right
  · exact fun j => (e (ofLex j).1).run.row _ (ofLex j).2.isLt
  · exact fun i => (e i).run.init.cap
  · exact (e k).right.le.trans (e k).run.init.cap
  · exact fun i => (Nat.sub_add_cancel (e i).right.le).symm
  exact fun i => (e i).diameter

#print axioms as_window
end
end SigmaOrdered
