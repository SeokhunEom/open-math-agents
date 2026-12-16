import SigmaRecoverVanish

/-! The third square base must vary with the first cofactor. In particular the outer bases are algebraically independent. -/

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

theorem motion (k : Walk a q r b z c P Q) (f : Window a q r b P Q)
    (e : Window b r z c P₁ Q₁) (m : Function.Commute P Q) :
    P (variableAt u z)≠0 := by
  intro t
  have y : scaleA a P (variableAt u z * factor P Q r b z)=0 := by
    have a : P (factor P Q r b z)=0 := P.map_algebraMap ⟨_,k.constant_factor⟩
    simp only [scaleA,Derivation.smul_apply,Derivation.leibniz,a,t,smul_zero,add_zero]
  have z : flow a q P Q (variableAt u r) =
      variableAt u r*(variableAt u z*factor P Q r b z) := by
    rw [←mul_assoc]
    exact k.expression
  have h := preserve_log _ _ (commute f m) (prime_nz f.prime) z y
  exact avoid f e (weight_mem f) h (vanish f e t)

lemma skip_pair (f : Window a q r b P Q) (t : P (variableAt u z)≠0) :
    AlgebraicIndependent (constants l) (pair u q z) := by
  apply algebraicIndependent_iff_deriv.mpr
  intro y
  let D := y true • Q + ((y false-y true*Q (variableAt u z))/P (variableAt u z)) • P
  refine ⟨D,?_⟩
  intro i
  cases i
  · change D (variableAt u z)=y false
    simp only [D,Derivation.add_apply,Derivation.smul_apply,smul_eq_mul,div_mul_cancel₀ _ t]
    ring
  change D (variableAt u q)=y true
  simp only [D,Derivation.add_apply,Derivation.smul_apply,smul_eq_mul,
    show P (variableAt u q)=0 from f.basis.2.1,
    show Q (variableAt u q)=1 from f.basis.2.2.2,mul_one,mul_zero,add_zero]

#print axioms motion
#print axioms skip_pair
end
end SigmaRecover
