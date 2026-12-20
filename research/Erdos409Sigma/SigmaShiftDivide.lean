import SigmaShiftAttained

/-! Subtract a listed residue combination before raising precision. -/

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

lemma subtract {z : A p l}
    (w : res p l z∈Submodule.span (K p l) (Set.range (line Y))) :
    ∃ C : I → A p l,(∀ i,(C i).val∈Tables l) ∧ res p l (z-∑ i,C i*Y i)=0 := by
  obtain ⟨f,h⟩ := (Submodule.mem_span_range_iff_exists_fun (K p l)).mp w
  choose C m r using fun i => (show Listed (f i).val from (f i).property)
  refine ⟨C,m,?_⟩
  rw [map_sub,map_sum,sub_eq_zero]
  simp only [map_mul,r]
  exact h.symm

lemma divide (v : Good x Y j f) (m : ∀ i,(X i).val∈Tables l)
    (b : Dash u N k)
    (t : (cost x Y j f-form (row X) (row Y))/sh u p k∈A p l) :
    Good x Y (j+k) (fun i => (f i-(X i).val)/sh u p k) := by
  refine ⟨v.low.add b l,fun i => div_mem (sub_mem (v.known i) (m i)) (tables l p b),?_⟩
  have r : form (fun i => (f i-(X i).val)/sh u p k) (row Y)=
      (form f (row Y)-form (row X) (row Y))/sh u p k := by
    simp only [form,←sum_sub_distrib,Finset.sum_div]
    exact sum_congr rfl fun i _ => by rw [div_mul_eq_mul_div,sub_mul]
  rw [cost,r,add,←div_div]
  simpa only [cost,sub_div,add_div,add_sub_assoc] using t

#print axioms subtract
#print axioms divide
end
end SigmaShift
