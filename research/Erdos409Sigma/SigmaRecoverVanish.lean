import SigmaRecoverEuler
import SigmaRecoverSlope

/-! Fixing the third base makes the slope obstruction vanish at that base. -/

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

def weight (a r : ℕ → ℕ) (P : Partial l) :=
  scaleA a P (variableAt u r)/variableAt u r

lemma weight_mem (f : Window a q r b P Q) : weight a r P∈belongs l a q := by
  have y : variableAt u a∈belongs l a q := source_mem l a q true
  have m := derivatives f.basis y (source_mem l a q false) f.next f.next
  exact div_mem (mul_mem (add_mem y (one_mem _)) m.1) f.next

lemma vanish (f : Window a q r b P Q) (e : Window b r z c P₁ Q₁)
    (s : P (variableAt u z)=0) :
    zeroAt u z (check (variableAt u b*variableAt u r^2) (weight a r P)) := by
  have i := nat_place u z r
  have g := partial_integral f e f.next
  have y := partial_integral f e (contains f e.output)
  have j : weight a r P∈place u z := by
    rw [weight,div_eq_mul_inv]
    exact mul_mem g (e.line (inv_mem (subset_adjoin (constants l) _ (Set.mem_singleton _))))
  apply reduce (nat_place u z b) i j (nonzero u r) (phi_inverse e)
  · refine ⟨_,mul_mem (mul_mem (pow_mem i 2) (nat_place u z c)) (nat_place u z z),?_⟩
    rw [transition e.step]
    ring
  have t : scaleA a P (variableAt u z)=0 := by
    simp only [scaleA,Derivation.smul_apply,s,smul_zero]
  have m : (2:U u)∈place u z := by simp
  exact ⟨_,mul_mem (add_mem (mul_mem (mul_mem (mul_mem m i) g) (nat_place u z c))
    (mul_mem (pow_mem i 2) y)) (nat_place u z z),
    identity (scale_state f) (prime_nz f.prime) (transition e.step) t⟩

#print axioms weight_mem
#print axioms vanish
end
end SigmaRecover
