import SigmaFrameOutputs

/-! Change area coordinates between two windows and rescale the output. -/

namespace SigmaFrame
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
variable {B : Type} [Field B] [Algebra B (U u)]
variable {F : Subfield (U u)}
variable {u₁ u₂ : ℕ → ℕ} {P₂ Q₂ : Partial l}

lemma chain (j : Walk a q r b z c P Q) (e : Window b r z c P₁ Q₁)
    (k : Walk b r z c u₁ u₂ P₁ Q₁) :
    area P Q r c z=factor P Q r b z*(variableAt u u₁*factor P₁ Q₁ z c u₁) := by
  have n := prime_nz e.prime
  apply mul_left_cancel₀ n
  rw [←mul_assoc _ (factor P Q r b z),j.multiply,k.multiply]
  unfold area jac
  rw [coordinates e.basis e.output P,coordinates e.basis e.output Q,
      coordinates e.basis e.next P,coordinates e.basis e.next Q]
  ring

lemma scaled (k : x∈constants l) :
    jac P Q g (y*w^2) (x*w)=x*w^2*jac P Q g y w := by
  have p : P x=0 := P.map_algebraMap ⟨_,k⟩
  have q : Q x=0 := Q.map_algebraMap ⟨_,k⟩
  simp only [jac,pow_two,Derivation.leibniz,smul_eq_mul,p,q]
  ring

#print axioms chain
#print axioms scaled
end
end SigmaFrame
