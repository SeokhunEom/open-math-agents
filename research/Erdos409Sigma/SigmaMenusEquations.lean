import SigmaMenusCovered
import SigmaMenusUniform

/-! A constant number of rational rules on every prescribed surface, uniformly in the coefficients. -/

namespace SigmaMenus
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
open SigmaSharp (Rule Fits Predicts Row matchesRow narrow)
open SigmaCofactor (start RareList rare_empty)
open SigmaSieve (Chain)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {I J K H : Type} {V W : ℕ → Finset J}
variable {X : ℕ → I → Prop} {Y : I → K} {P : ℕ → I → J → Prop} {g : ℕ → I}

open SigmaLabels (Form onForm)

theorem equations (k : ℕ) :
    ∃ d : ℕ,0<d ∧ ∀ᶠ N : ℕ in atTop,∀ p : Form,∃ (E : Finset (ℕ × ℕ)) (V : Finset Rule),
      E.card^(d+1) ≤ N^d ∧ V.card ≤ d ∧
      ∀ a q,Chain N 4 a q → (∀ j≤3,a j^9 ≤ N^10 ∧ q j^9 ≤ N^10) →
        onForm k p (a 0) (q 0) (q 1) →
        (q 0,a 0)∈E ∨ ∃ F∈V,Fits d F ∧ Predicts F (a 0) (q 0) (q 1) (q 2) := by
  obtain ⟨d,p,h⟩ := uniform (occurs k) (coverage k)
  refine ⟨d,p,?_⟩
  filter_upwards [h] with N n
  intro P
  obtain ⟨E,V,e,v,c⟩ := n P
  refine ⟨E,V,e,v,?_⟩
  intro a q s l h
  rcases c _ ⟨a,q,s,l,h,rfl⟩ with t|⟨F,t,m,w,b,z⟩
  · exact Or.inl t
  exact Or.inr ⟨F,t,b.up w,z⟩

#print axioms equations
end
end SigmaMenus
