import SigmaCoarseResidue

/-! The residues of table constants form a subfield. -/

namespace SigmaCoarse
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

def Listed (x : L p l) := ∃ y : A p l, y.val∈Tables l ∧ res p l y=x

def K (p : ℕ) [Fact p.Prime] (l : Tendsto N u atTop) : Subfield (L p l) where
  carrier := {x | Listed x}
  zero_mem' := ⟨0,zero_mem _,map_zero _⟩
  one_mem' := ⟨1,one_mem _,map_one _⟩
  mul_mem' := by
    rintro x y ⟨a,h,rfl⟩ ⟨b,g,rfl⟩
    exact ⟨a*b,mul_mem h g,map_mul _ _ _⟩
  add_mem' := by
    rintro x y ⟨a,h,rfl⟩ ⟨b,g,rfl⟩
    exact ⟨a+b,add_mem h g,map_add _ _ _⟩
  neg_mem' := by
    rintro x ⟨a,h,rfl⟩
    exact ⟨-a,neg_mem h,map_neg _ _⟩
  inv_mem' := by
    rintro x ⟨a,h,rfl⟩
    by_cases t : res p l a=0
    · exact ⟨0,zero_mem _,by rw [t,inv_zero,map_zero]⟩
    obtain ⟨m,e⟩ := (nonzero a).mp t
    let b : A p l := ⟨a.val⁻¹,e⟩
    have w : a*b=1 := Subtype.ext (mul_inv_cancel₀ m)
    refine ⟨b,inv_mem h,?_⟩
    apply Eq.symm
    apply inv_eq_of_mul_eq_one_right
    rw [←map_mul,w,map_one]

lemma inside {x : A p l} (h : x.val∈Tables l) : res p l x∈K p l :=
  ⟨x,h,rfl⟩

#print axioms inside
end
end SigmaCoarse
