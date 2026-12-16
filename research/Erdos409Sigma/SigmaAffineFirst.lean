import SigmaAffineIntegral

/-! Specializing the first base to a polynomial in the middle base. -/

namespace SigmaAffine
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
open SigmaPlace
open Polynomial
variable {P₁ Q₁ : Partial l} {v g h : U u}
open SigmaBranch (flow flow_a flow_q zeroAt clear_third contains)
open SigmaRecover
variable {α β γ : U u}

lemma same_eval (e : Window b r z c P₁ Q₁) (p : Polynomial (constants l)) :
    Link l r z (aeval (variableAt u r) p) (aeval (variableAt u r) p) :=
  Link.same e (SigmaSeparation.value _ _)

lemma linkQ (e : Window b r z c P₁ Q₁)
    (h₁ : α∈constants l) (h₂ : β∈constants l) (h₃ : γ∈constants l) (v : α≠0)
    (j : variableAt u z=α*variableAt u q+γ+β*variableAt u r^n) :
    ∃ p : Polynomial (constants l), Link l r z (variableAt u q) (aeval (variableAt u r) p) := by
  let A : constants l := ⟨α,h₁⟩
  let B : constants l := ⟨β,h₂⟩
  let G : constants l := ⟨γ,h₃⟩
  let p := -(C G+C B*X^n)*C A⁻¹
  refine ⟨p,(same_eval e p).raise (nat_place u z q) ?_⟩
  refine ⟨_,e.constant_inv h₁,?_⟩
  simp only [p,map_mul,map_add,map_neg,map_pow,aeval_X,aeval_C]
  change variableAt u q- -(γ+β*variableAt u r^n)*α⁻¹=variableAt u z*α⁻¹
  rw [j]
  field_simp
  ring

lemma not_lone (e : Window b r z c P₁ Q₁)
    (h₂ : β∈constants l) (h₃ : γ∈constants l) :
    variableAt u z≠γ+β*variableAt u r^n := by
  intro w
  exact no_inverse e.prime (w.symm ▸ e.line (inv_mem (add_mem (constant e h₃).line
    (mul_mem (constant e h₂).line (pow_mem (linkR e).line n)))))

#print axioms same_eval
#print axioms linkQ
#print axioms not_lone
end
end SigmaAffine
