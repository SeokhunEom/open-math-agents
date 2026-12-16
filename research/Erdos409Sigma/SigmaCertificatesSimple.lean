import SigmaCertificatesClear

/-! Clear the separable minimal polynomial and retain a controlled nonzero derivative. -/

namespace SigmaCertificates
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
open SigmaTables (localField plain_le)
open SigmaLinear (Param Family value spec slope Simple)
open Polynomial
variable {a q r x y p : ℕ → ℕ} {f g : ℕ → Param 2} {d k m n : ℕ} {X Y : U u}
variable {I J K : Type} {c : ℕ → J}

theorem simple (m : variableAt u a∈small (rate_top l))
    (n : variableAt u q∈small (rate_top l)) (h : X∈small (rate_top l))
    (s : X∈SigmaSharp.belongs l a q) :
    ∃ P : Poly,Full l a q P ∧ (P.map (code u a q)).eval X=0 ∧
      (P.map (code u a q)).derivative.eval X≠0 ∧
      (P.map (code u a q)).derivative.eval X∈small (rate_top l) := by
  let B := BasePair l a q
  have b : B ≤ SigmaTables.bounded l := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨j,rfl⟩
    cases j
    · exact n
    exact m
  let H := minpoly B X
  have e : aeval X H=0 := minpoly.aeval B X
  have v : aeval X H.derivative≠0 :=
    (minpoly.irreducible (mem_acl.mp s).isIntegral).separable.aeval_derivative_ne_zero e
  have k := SigmaSharp.evaluate_mem b h H.derivative
  obtain ⟨P,g,p,t,j,r⟩ := clear m n H
  refine ⟨P,p,?_⟩
  rw [aeval_def,←eval_map] at e v k
  rw [r,derivative_C_mul,derivative_map,eval_mul,eval_C,eval_mul,eval_C,e,mul_zero]
  exact ⟨rfl,mul_ne_zero j v,mul_mem t.2 k⟩

#print axioms simple
end
end SigmaCertificates
