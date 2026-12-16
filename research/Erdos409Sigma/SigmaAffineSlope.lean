import SigmaAffineExpansion

/-! Eliminating the state gives a nonzero rational specialization for the scaled velocity. -/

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

lemma eliminate (m : x∈place u z) (a : w∈place u z)
    (p : zeroAt u z (eqn h x)) (s : zeroAt u z (SigmaRecover.slope h w x)) :
    zeroAt u z (topPart x*w-lowPart x) := by
  have i : phi x∈place u z := add_mem (add_mem (pow_mem m _) m) (one_mem _)
  have j : (2:U u)∈place u z := by simp
  convert (s.mul i).sub (p.mul (add_mem i (mul_mem (mul_mem m a)
    (add_mem (mul_mem j m) (one_mem _))))) using 1
  unfold topPart lowPart SigmaRecover.slope eqn phi
  ring

lemma linkW (f : Window a q r b P Q) (e : Window b r z c P₁ Q₁) :
    Link l r z (weight a r P) (lowPart (variableAt u r)/topPart (variableAt u r)) := by
  have i := linkR e
  have m : weight a r P∈place u z := by
    rw [weight,div_eq_mul_inv]
    exact mul_mem (partial_integral f e f.next) (e.line (inv_mem i.line))
  have p : zeroAt u z (eqn (variableAt u b*variableAt u r^2) (variableAt u r)) := by
    refine ⟨_,mul_mem (mul_mem (pow_mem i.mem 2) (nat_place u z c)) (nat_place u z z),?_⟩
    rw [transition e.step]
    ring
  have a : topPart (variableAt u r)∈axis l r := by
    have g := SigmaSeparation.value (variableAt u r) (topPart (X:Polynomial (constants l)))
    simpa [topPart,map_ofNat] using g
  have b₀ : lowPart (variableAt u r)∈axis l r :=
    mul_mem (sub_mem (mul_mem (pow_mem i.line 3) (add_mem i.line (one_mem _))) i.phi.line)
      i.phi.line
  refine ⟨m,div_mem b₀ a,?_⟩
  convert (eliminate i.mem m p (slope_zero f e)).mul (e.line (inv_mem a)) using 1
  have v := high_ne e
  field_simp

#print axioms eliminate
#print axioms linkW
end
end SigmaAffine
