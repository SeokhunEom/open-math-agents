import SigmaAffineSlopeParts

/-! Differentiate the state identity at its double contact with the third prime. -/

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

lemma expansion (m : D h=h+1) (j : x≠0) (p : eqn h x=x^2*y*t^2) :
    SigmaRecover.slope h (D x/x) x=t*((2*x*D x*y+x^2*D y)*t+2*x^2*y*D t) := by
  have a := congrArg D p
  simp only [eqn,phi,map_add,Derivation.leibniz,Derivation.leibniz_pow,smul_eq_mul,
    m,Derivation.map_one_eq_zero] at a
  norm_num at a
  rw [SigmaRecover.slope,phi,mul_assoc _ x (D x/x),mul_div_cancel₀ _ j]
  linear_combination a

lemma slope_zero (f : Window a q r b P Q) (e : Window b r z c P₁ Q₁) :
    zeroAt u z (SigmaRecover.slope (variableAt u b*variableAt u r^2) (weight a r P) (variableAt u r)) := by
  have i := nat_place u z r
  have m : (2:U u)∈place u z := by simp
  have g := partial_integral f e f.next
  have y := partial_integral f e (contains f e.output)
  have k := partial_integral f e (contains f e.next)
  exact ⟨_,add_mem (mul_mem (add_mem (mul_mem (mul_mem (mul_mem m i) g) (nat_place u z c))
    (mul_mem (pow_mem i 2) y)) (nat_place u z z))
      (mul_mem (mul_mem (mul_mem m (pow_mem i 2)) (nat_place u z c)) k),
    expansion (scale_state f) (prime_nz f.prime) (transition e.step)⟩

#print axioms expansion
#print axioms slope_zero
end
end SigmaAffine
