import SigmaShiftPrepare

/-! Recover the original coordinates over the table field. -/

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

theorem independent (v : LinearIndependent (K p l) (line Y)) :
    LinearIndependent (Tables l) (row Y) := by
  apply Fintype.linearIndependent_iff.mpr
  intro f t j
  by_contra w
  have h : (f j).val≠0 := fun a => w (Subtype.ext a)
  let g i := (f i).val/(f j).val
  have c (i) : g i∈Tables l := div_mem (f i).property (f j).property
  have z : form g (row Y)=0 := by
    have a : (∑ i,(f i).val*row Y i)=0 := t
    rw [←zero_div (f j).val,←a,Finset.sum_div]
    exact sum_congr rfl fun i _ => div_mul_eq_mul_div _ _ _
  have b := orthogonal v c (z.symm ▸ (zero_mem (A p l)))
  have a := singular v c b 0 z.symm (map_zero _) j
  rw [show (⟨g j,b j⟩ : A p l)=1 from Subtype.ext (div_self h),map_one] at a
  exact one_ne_zero a

theorem exchange (v : LinearIndependent (Tables l) Z)
    (w : LinearIndependent (K p l) (line Y)) (h : ∀ i,row Y i∈space l Z) :
    ∃ C : I → I → U u,(∀ i j,C i j∈Tables l) ∧ ∀ i,form (C i) (row Y)=Z i := by
  have a : space l (row Y) ≤ space l Z :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr h)
  have : FiniteDimensional (Tables l) (space l Z) :=
    FiniteDimensional.span_of_finite _ (Set.finite_range Z)
  have b := Submodule.eq_of_le_of_finrank_eq a
    ((finrank_span_eq_card (independent w)).trans (finrank_span_eq_card v).symm)
  apply matrix
  rw [b]
  exact fun i => Submodule.subset_span (Set.mem_range_self i)

#print axioms independent
#print axioms exchange
end
end SigmaShift
