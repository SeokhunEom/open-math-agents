import SigmaBoxConstraint

/-! The same finite family and common prime may be used for all selected coordinates. -/

namespace SigmaBox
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
open SigmaTables (Broad constants plain)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
open SigmaTables (localField plain_le)
open SigmaLinear (Param Family value spec slope Simple)
open Polynomial
variable {d k m n : ℕ} {z : Fin d → ℕ → ℕ} {r x y p : ℕ → ℕ} {f g : ℕ → Param d} {X Y : U u}
variable {I J K : Type} {c : ℕ → J}
open SigmaLinear (Plane Batch Box GoodAt Works limit degreeSum rootIndex heightIndex index_pos allowance rational)
variable {R S : ℕ → ℕ → Prop} {d₀ : ℕ} {w : ℕ → I → ℕ} {c₀ : I → ℕ → Prop}
variable {g₀ : ℕ}

lemma all_rows (s : Finset I) (f : I → ℕ → ℕ → Prop)
    (a : ∀ j,Constraint u N (f j)) :
    Constraint u N (fun i p => ∀ j∈s,f j i p) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,.of_forall fun _ => ⟨1,one_pos,by simp,by simp⟩⟩
  | @insert j s _ ih =>
    simpa only [Finset.forall_mem_insert] using (a j).and ih

variable [Fintype I]

theorem batch (v : ∀ j,Chart u N z (fun i => w i j)) :
    ∃ A : ℕ → Finset (Family d),Small u N plain A ∧
      (∃ C : ℕ,∀ i,degreeSum (A i)≤ C) ∧
      Constraint u N (fun i p => GoodAt (A i) p (fun j => (w i j:ℤ))) := by
  let A (i : ℕ) := univ.image fun j => (v j).P i
  have y : Small u N plain (fun i j => (v j).P i) :=
    SigmaLookup.tuple fun j => (v j).few
  refine ⟨A,y.map fun b => univ.image b,⟨Fintype.card I * ∑ j,(v j).deg,?_⟩,?_⟩
  · intro i
    apply (sum_le_card_nsmul (A i) (fun p : Family d => p.natDegree) (∑ j,(v j).deg) ?_).trans
    · simpa only [smul_eq_mul,card_univ] using Nat.mul_le_mul_right (∑ j,(v j).deg)
        (show (A i).card ≤ (univ : Finset I).card from card_image_le)
    intro x h
    obtain ⟨j,b,rfl⟩ := mem_image.mp h
    exact ((v j).degree i).trans (single_le_sum (fun j _ => Nat.zero_le ((v j).deg)) b)
  obtain ⟨k,h⟩ := all_rows univ _ (fun j => (v j).constraint)
  refine ⟨k,?_⟩
  filter_upwards [h] with i e
  obtain ⟨n,p,q₀,f⟩ := e
  refine ⟨n,p,q₀,fun m u₁ => ⟨args z i,fun j =>
    ⟨_,mem_image_of_mem (fun j => (v j).P i) (mem_univ j),?_⟩⟩⟩
  exact f m u₁ j (mem_univ j)

#print axioms all_rows
#print axioms batch
end
end SigmaBox
