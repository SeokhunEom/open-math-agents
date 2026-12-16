import SigmaOrderedIndex

/-! The three blocks inherit the independent set, algebraic spanning property and triangular derivative identities. -/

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
open SigmaSaving (join Axis)
variable {A I J E : Type}
variable [Field E] [CharZero E] [LinearOrder A] [LinearOrder I] [LinearOrder J]
variable [Fintype A] [Fintype I] [Fintype J]
variable {s : A → E} {X : I → E} {q a : J → E} {W : Set (Index A I J)}
variable {d : Idx W → Derivation ℚ E E}

theorem basis (w : W = keep (read s X q)) :
    AlgebraicIndependent ℚ (frame s X q W) := by
  let f (i : Idx W) : ↥(keep (read s X q)) := ⟨tag W i,w ▸ tag_mem W i⟩
  have t : Function.Injective f :=
    fun _ _ l => tag_injective W (congrArg Subtype.val l)
  convert! (independent (read s X q)).comp f t using 1
  funext j
  exact (read_tag _ _ _ _ _).symm

lemma contains (w : W = keep (read s X q)) (j : Index A I J) :
    read s X q j ∈ Hull (frame s X q W) := by
  apply spans _ j
  intro p h
  obtain ⟨i,rfl⟩ := tag_all W p (w.symm ▸ h)
  rw [read_tag]
  exact axis _ i

lemma precedes (w : W = keep (read s X q)) (h : Coordinates (frame s X q W) d)
    (i : Idx W) {j : Index A I J} (l : j < tag W i) : d i (read s X q j) = 0 := by
  apply fixes _ l
  intro p a b
  obtain ⟨k,rfl⟩ := tag_all W p (w.symm ▸ a)
  have n : i ≠ k := fun e => b.ne (congrArg (tag W) e.symm)
  rw [read_tag,h.dual]
  simp only [n,↓reduceIte]

#print axioms basis
#print axioms contains
#print axioms precedes
end
end SigmaOrdered
