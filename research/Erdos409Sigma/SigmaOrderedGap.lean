import SigmaOrderedFibre

/-! Uniformly few initial states fit in an interval shorter by a fixed power than the first large square base. -/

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
open SigmaUltralog (Z N)
open SigmaRank (Run Tag Difference readAt)
open SigmaSaving (starts first initial input output atStep)
variable {I : Type} {h m M B : ℕ} {q a : ℕ → ℕ}
open MvPolynomial

theorem close_starts (m : ℕ) (hp : 0 < h) :
    ∃ d T : ℕ, ∀ M > T, ∀ B : ℕ, 0 < B → ∀ S : Finset ℕ,
      (∀ x ∈ S,∃ q a,Run m M q a ∧ x = a 0*q 0^2 ∧ B < x ∧ (x-B)^h*M ≤ (q 0)^h) →
      S.card ≤ d := by
  obtain ⟨d,T,v⟩ := local_equation 0 m hp
  refine ⟨d,T,?_⟩
  intro M w B bp S e
  obtain ⟨f,n,t,c⟩ := v M w B
  apply small_fibre n t
  intro x l
  obtain ⟨q,a,r,rfl,k,j⟩ := e x l
  have u : Short 0 h m M B q a := ⟨r,bp,k,by rw [pow_zero,mul_one]; exact j⟩
  have b := c q a u (fun _ => (.entry ⟨0,r.len⟩, .zero))
  unfold observe at b
  simpa only [readAt,SigmaRank.state,Nat.cast_zero,sub_zero] using b

#print axioms close_starts
end
end SigmaOrdered
