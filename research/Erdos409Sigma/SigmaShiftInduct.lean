import SigmaShiftPrepare

/-! Orthogonalize each bounded family by selecting one new residue at a time. -/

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

def Can (p : ℕ) [Fact p.Prime] (l : Tendsto N u atTop) (I : Type) :=
  ∀ Z : I → U u,LinearIndependent (Tables l) Z →
    (∀ᶠ i in u,Bounded (N i^5) (sample Z i)) →
    ∃ Y : I → A p l,LinearIndependent (K p l) (line Y) ∧ ∀ i,row Y i∈space l Z

lemma step (h : Can p l I) : Can p l (Option I) := by
  intro D v b
  obtain ⟨Y,w,m⟩ := h (D ∘ some) (linearIndependent_option.mp v).1
    (b.mono fun _ g i => g (some i))
  obtain ⟨P⟩ := prepare v b m w
  obtain ⟨j,f,t,a⟩ := P.free
  let E : Option I → A p l
    | none => ⟨_,t.fit⟩
    | some i => Y i
  refine ⟨E,linearIndependent_option.mpr ⟨w,a⟩,?_⟩
  rintro (_|i)
  · obtain ⟨r,g,_,e⟩ := express m t
    change cost (D none) Y j f∈space l D
    rw [←e]
    exact form_mem (fun i => Submodule.subset_span (Set.mem_range_self i)) g
  exact Submodule.span_mono (Set.range_comp_subset_range some D) (m i)

theorem can (p : ℕ) [Fact p.Prime] (l : Tendsto N u atTop) (I : Type) [Fintype I] :
    Can p l I := by
  refine Fintype.induction_empty_option (P:=fun I [_] => Can p l I) ?_ ?_ ?_ I
  · intro J I _ e ih Z v b
    obtain ⟨Y,w,m⟩ := ih (Z ∘ e) (v.comp e e.injective)
      (b.mono fun _ h i => h (e i))
    exact ⟨Y ∘ e.symm,w.comp e.symm e.symm.injective,
      fun i => Submodule.span_mono (Set.range_comp_subset_range e Z) (m (e.symm i))⟩
  · intro Z _ _
    exact ⟨0,linearIndependent_empty_type,fun i => isEmptyElim i⟩
  · intro J _ ih; exact step ih

#print axioms step
#print axioms can
end
end SigmaShift
