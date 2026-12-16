import SigmaSavingDiameter

/-! Greedy algebraic independence on an arbitrary finite ordered list, and a cardinality comparison in its algebraic hull. -/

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
variable {A I J E : Type} [Field E] [CharZero E]
variable [LinearOrder J] [Fintype J] {x : J → E}

def past (x : J → E) (j : J) := x '' Set.Iio j
def keep (x : J → E) : Set J := {j | x j ∉ (adjoin ℚ (past x j)).acl}

theorem independent (x : J → E) :
    AlgebraicIndependent ℚ (fun i : ↥(keep x) => x i.val) := by
  let e : J ≃o Fin (Fintype.card J) := (Fintype.orderIsoFinOfCardEq J rfl).symm
  let t (j : ↥(keep x)) := (e j.val).val
  have v : Function.Injective t :=
    Fin.val_injective.comp (e.injective.comp Subtype.val_injective)
  apply ai_iff_li_differential.mpr
  apply SigmaRank.by_time t _ v (fun i => dSpan ℚ (past x i.val))
  · exact fun i h => i.property (mem_dSpan.mp h)
  intro i j l
  have b : e j.val < e i.val := l
  exact D_mem_dSpan ⟨j.val,e.lt_iff_lt.mp b,rfl⟩

omit [LinearOrder J] in
lemma compare [Fintype I] {f : I → E} {g : J → E}
    (a : AlgebraicIndependent ℚ f) (h : ∀ i,f i ∈ Hull g) :
    Fintype.card I ≤ Fintype.card J := by
  have l := ai_iff_li_differential.mp a
  have p : dSpan ℚ (Set.range f) ≤ dSpan ℚ (Set.range g) := by
    apply dSpan_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    exact h i
  simp only [dSpan,←Set.range_comp] at p
  rw [←finrank_span_eq_card l]
  have := Module.Finite.span_of_finite E (Set.finite_range (D ℚ E ∘ g))
  exact (Submodule.finrank_mono p).trans (finrank_range_le_card _)

#print axioms independent
#print axioms compare
end
end SigmaOrdered
