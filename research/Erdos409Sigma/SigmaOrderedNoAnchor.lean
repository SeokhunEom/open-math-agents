import SigmaOrderedSingle

/-! Drop the constant anchor from the selected set and specialize the lower bound to one row. -/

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
open SigmaSaving (Box Boxes Flow balance)
open SigmaUltralog (Z N N_add)
variable {A I J T : Type} {D₀ h : ℕ} {u : Ultrafilter ℕ}
variable {M B : ℕ → ℕ} {X r z : ℕ → I → ℕ} {q a y b : ℕ → J → ℕ}
variable {W : Set (Index Unit I J)}
variable [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J]

omit [Fintype I] [Fintype J] in
lemma no_anchor (w : W = keep (read (anchorField (N u (fun _ => 1))) (Z u X) (Z u q))) :
    Fintype.card ↥(Params W) = 0 := by
  apply Fintype.card_eq_zero_iff.mpr
  constructor
  rintro ⟨i,k⟩
  have t : par i ∈ W := k
  rw [w,SigmaSaving.lift_one] at t
  exact t (one_mem _)

omit [LinearOrder J] [LinearOrder I] in
lemma Window.single_bound {M : ℕ} {X r z : I → ℕ} {q a y b : J → ℕ}
    (e : Window D₀ h M 1 X r z q a y b)
    (p : 0 < h) (c : Fintype.card I ≤ 1) (W : Set (Index Unit I J))
    (ac : Fintype.card ↥(Params W) = 0) (l : D₀+1 ≤ Fintype.card (Idx W)) :
    (1/(h:ℝ))*log (M:ℝ) ≤ balance 1 (slice (anchor 1) (Params W)) (slice z (Roots W))
      (slice r (Roots W)) (slice y (Steps W)) := by
  simp only [Idx,SigmaSaving.Axis,Fintype.card_sum,ac,zero_add] at l
  have t := subbox e.box (Params W) (Roots W) (Steps W)
  exact single p e.box.hi ((Fintype.card_le_of_injective
    (fun i : ↥(Roots W) => i.val) Subtype.val_injective).trans c) ac l
    (fun i => ⟨t.integral i,e.close i.val⟩) (fun j => (t.step j).high) t.above _

#print axioms no_anchor
#print axioms Window.single_bound
end
end SigmaOrdered
