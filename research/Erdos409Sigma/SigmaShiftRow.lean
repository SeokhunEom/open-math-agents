import SigmaMinorCost

/-! If residues are independent, a vanishing integral combination has no unit coefficients. -/

namespace SigmaShift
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
open SigmaWidePath (Tables)
open SigmaRange (Dash)
open SigmaProbes (form)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop} {p : ℕ} [Fact p.Prime]
variable {x y z : U u} {a b c : ℕ → ℚ} {j k : ℕ → ℕ}
variable {I : Type} [Fintype I] {Z : I → U u}
open SigmaProbes (sample lift lift_sample form_lift)
open SigmaCoarse
variable {q b₀ d : ℕ} {X Y : I → A p l} {e f g : I → U u} {r t : ℕ → ℕ}

abbrev row (Y : I → A p l) (i : I) := (Y i).val
abbrev line (Y : I → A p l) := fun i => res p l (Y i)

lemma lift_form (C : I → A p l) :
    (∑ i,C i*Y i).val=form (row C) (row Y) := by
  change (A p l).subtype (∑ i,C i*Y i)=_
  rw [map_sum]
  rfl

lemma singular (v : LinearIndependent (K p l) (line Y))
    (c : ∀ i,e i∈Tables l) (a : ∀ i,e i∈A p l)
    (t : A p l) (s : t.val=form e (row Y)) (u₀ : res p l t=0) (j : I) :
    res p l ⟨e j,a j⟩=0 := by
  let C : I → A p l := fun i => ⟨e i,a i⟩
  have w : t=∑ i,C i*Y i := Subtype.ext (s.trans (lift_form C).symm)
  rw [w,map_sum] at u₀
  simp only [map_mul] at u₀
  let f : I → K p l := fun i => ⟨res p l (C i),inside (x:=C i) (c i)⟩
  have z : ∑ i,f i • line Y i=0 := u₀
  exact congrArg Subtype.val (Fintype.linearIndependent_iff.mp v f z j)

#print axioms lift_form
#print axioms singular
end
end SigmaShift
