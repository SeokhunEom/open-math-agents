import SigmaShiftAttained

/-! Track the leading coefficient on extending a spanning family. -/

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
open SigmaMinor (Bounded)
open SigmaProbes (combine combine_mem compose)
variable {D : Option I → U u}

abbrev space (l : Tendsto N u atTop) (Z : I → U u) :=
  Submodule.span (Tables l) (Set.range Z)

lemma form_mem {J : Type} {R : J → U u} (m : ∀ i,Z i∈space l R)
    (b : ∀ i,f i∈Tables l) : form f Z∈space l R := by
  let g : I → Tables l := fun i => ⟨_,b i⟩
  exact (space l R).sum_mem fun i _ => (space l R).smul_mem (g i) (m i)

omit [Fintype I] in
lemma matrix {J : Type} {R : J → U u} [Fintype J]
    (m : ∀ i,Z i∈space l R) :
    ∃ C : I → J → U u,(∀ i j,C i j∈Tables l) ∧ ∀ i,form (C i) R=Z i := by
  choose C h using fun i => (Submodule.mem_span_range_iff_exists_fun (Tables l)).mp (m i)
  exact ⟨fun i j => (C i j).val,fun i j => (C i j).property,h⟩

lemma express (m : ∀ i,row Y i∈space l (D ∘ some)) (t : Good (D none) Y j f) :
    ∃ r : Option I → U u,(∀ i,r i∈Tables l) ∧
      r none=(sh u p j)⁻¹ ∧ form r D=cost (D none) Y j f := by
  obtain ⟨c,h⟩ := (Submodule.mem_span_range_iff_exists_fun (Tables l)).mp
    (form_mem m t.known)
  let r : Option I → U u
    | none => (sh u p j)⁻¹
    | some i => (c i).val
  refine ⟨r,?_,rfl,?_⟩
  · rintro (_|i)
    · exact inv_mem (tables l p t.low)
    exact (c i).property
  rw [form,Fintype.sum_option,cost]
  change (sh u p j)⁻¹*D none + (∑ i,c i • (D ∘ some) i)=_
  rw [h,div_eq_mul_inv,mul_comm]

#print axioms form_mem
#print axioms matrix
#print axioms express
end
end SigmaShift
