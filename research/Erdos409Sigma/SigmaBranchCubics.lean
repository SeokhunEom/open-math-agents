import SigmaBranchAvoid

/-! A power saving for the starts satisfying any of a short list of arbitrary rational cubics. -/

namespace SigmaBranch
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
open SigmaSharp
open SigmaTables (Broad plain constants axes Partial Surface input atIndex listed allowed ringAt jac)
open SigmaThreeMin (Step)
open SigmaGenericPair (pair)
variable {u : Ultrafilter ℕ} {N a q b r z c m : ℕ → ℕ} {l : Tendsto N u atTop}
variable {x y w t : U u} {P Q D : Partial l} {i k n d : ℕ}
open SigmaCofactor (start forward)
open SigmaSieve (Chain)
variable {A R : ℕ → ℕ → ℕ}
open MvPolynomial SigmaPlace
open SigmaCofactor (shift)

theorem cubics :
  ∃ d : ℕ,0<d ∧ ∀ᶠ n : ℕ in atTop,∀ V : Finset Form,V.card^d ≤ n →
    ∃ E : Finset (ℕ × ℕ),E.card^(d+1) ≤ n^d ∧
      ∀ a q,district n a q → (∃ p∈V,hit p (a 0) (q 0) (q 1)) → (q 0,a 0)∈E := by
  let K := fun n (x : ℕ × ℕ) j => ∃ a q,district n a q ∧
    hit j (a 0) (q 0) (q 1) ∧ (q 0,a 0)=x
  have b : saving K := by
    apply savings
    intro u N x y l d c t
    choose! A R s p e using fun i (h : K (N i) (x i) (y i)) => h
    have z : Broad u N (start R A 0) := by
      intro k E f
      filter_upwards [d k E f,t] with i g w
      exact fun v => g (by rw [←e i w];exact v)
    exact avoid l (t.mono fun i w => s i w) z c (t.mono fun i w => p i w)
  obtain ⟨d,p,t⟩ := b
  refine ⟨d,p,?_⟩
  filter_upwards [t] with n t
  intro V g
  obtain ⟨E,v,e⟩ := t V g
  refine ⟨E,v,?_⟩
  rintro a q w ⟨j,m,r⟩
  exact e _ ⟨j,m,a,q,w,r,rfl⟩

#print axioms cubics
end
end SigmaBranch
