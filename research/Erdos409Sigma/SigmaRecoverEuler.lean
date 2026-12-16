import SigmaRecoverCommuting

/-! The scaled first partial derivative preserves integrality of prime coordinates at the third base. -/

namespace SigmaRecover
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

lemma partial_integral (f : Window a q r b P Q) (e : Window b r z c P₁ Q₁)
    {n : ℕ → ℕ} (m : variableAt u n∈belongs l a q) :
    scaleA a P (variableAt u n)∈place u z := by
  have t := clear_third f e m (source_mem l a q false) (nat_mem l n) (nat_mem l q)
  have k : (variableAt u r)⁻¹∈place u z :=
    e.line (inv_mem (subset_adjoin (constants l) _ (Set.mem_singleton _)))
  simp only [jac,f.basis.2.1,f.basis.2.2.2,mul_one,mul_zero,sub_zero] at t
  have h := mul_mem k t
  rw [inv_mul_cancel_left₀ (prime_nz f.prime)] at h
  exact mul_mem (add_mem (nat_place u z a) (one_mem _)) h

lemma scale_state (f : Window a q r b P Q) :
    scaleA a P (variableAt u b*variableAt u r^2)=variableAt u b*variableAt u r^2+1 := by
  rw [eq_sub_of_add_eq (SigmaBracketBound.step f.step)]
  simp only [scaleA,Derivation.smul_apply,smul_eq_mul,pow_two,map_add,map_sub,
    Derivation.leibniz,Derivation.map_one_eq_zero,show P (variableAt u a)=1 from f.basis.1,
    show P (variableAt u q)=0 from f.basis.2.1]
  ring

#print axioms partial_integral
#print axioms scale_state
end
end SigmaRecover
