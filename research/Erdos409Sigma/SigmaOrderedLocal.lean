import SigmaOrderedProduct

/-! One polynomial for every choice of signed differences from arbitrary positions in a fixed-length run, simultaneously throughout a short interval of initial states. -/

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
variable {I : Type} {D₀ h m M B : ℕ} {q a : ℕ → ℕ}
open MvPolynomial

theorem local_equation (D₀ m : ℕ) (p : 0 < h) :
    ∃ d T : ℕ, ∀ M > T, ∀ B : ℕ, ∃ f : MvPolynomial (Fin (D₀+1)) ℚ,
      f ≠ 0 ∧ f.totalDegree ≤ d ∧
      ∀ q a,Short D₀ h m M B q a → ∀ t : Tags D₀ m,eval (observe q a t) f = 0 := by
  obtain ⟨P,n,T,e⟩ := polynomial D₀ m p
  obtain ⟨d,u⟩ := SigmaProduct.restrict P n
  refine ⟨d,T,?_⟩
  intro M b B
  obtain ⟨f,w,v,k⟩ := u (readings D₀ m h M B) (e M b B)
  exact ⟨f,w,v,fun q a r t => k _ ⟨q,a,r,t,rfl⟩⟩

#print axioms local_equation
end
end SigmaOrdered
