import SigmaOrderedCount

/-! Slice every coordinate block by its independent positions. A sufficiently small diameter makes the selected box pay at least one whole unit of height. -/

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
open SigmaUltralog (Z N)
variable {A I J : Type} {D₀ h M B : ℕ}
variable {X r z : I → ℕ} {q a y b : J → ℕ}

abbrev anchor (B : ℕ) (_ : Unit) := B

structure Window (D₀ h M B : ℕ) (X r z : I → ℕ) (q a y b : J → ℕ) : Prop where
  box : Box M 1 (anchor B) X r z q a y b
  cap : ∀ i,X i ≤ M^5
  bound : B ≤ M^5
  eq : ∀ i,X i = z i + B
  close : ∀ i,z i^h * M ≤ (r i*M^D₀)^h

lemma subbox {s : A → ℕ} (e : Box M 1 s X r z q a y b)
    (P : Set A) (U : Set I) (V : Set J) :
    Box M 1 (slice s P) (slice X U) (slice r U) (slice z U)
      (slice q V) (slice a V) (slice y V) (slice b V) :=
  ⟨e.pos,e.hi,fun i => e.par i.val,fun i => e.prime i.val,fun i => e.above i.val,
    fun i => e.root i.val,fun i => e.integral i.val,fun j => e.step j.val⟩

lemma Window.lower [Fintype I] [Fintype J] (e : Window D₀ h M B X r z q a y b)
    (p : 0 < h) (w : 7*h ≤ Fintype.card I) (W : Set (Index Unit I J))
    (l : (D₀+1)*Fintype.card I ≤ Fintype.card (Idx W)) :
    log (M:ℝ) ≤ balance 1 (slice (anchor B) (Params W)) (slice z (Roots W))
      (slice r (Roots W)) (slice y (Steps W)) := by
  simp only [Idx,SigmaSaving.Axis,Fintype.card_sum] at l
  have t := subbox e.box (Params W) (Roots W) (Steps W)
  exact result p w e.box.hi (Fintype.card_le_of_injective
    (fun i : ↥(Roots W) => i.val) Subtype.val_injective) (by
    rw [←Fintype.card_unit]
    exact Fintype.card_le_of_injective (fun i : ↥(Params W) => i.val) Subtype.val_injective) l
    (fun i => ⟨t.integral i,e.close i.val⟩) (fun j => (t.step j).high)
    t.above (fun i => ⟨t.par i,e.bound⟩)

#print axioms subbox
#print axioms Window.lower
end
end SigmaOrdered
