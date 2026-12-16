import SigmaLogarithmRatio

/-! Differentiate the first prime in the ring at the third prime. -/

namespace SigmaLogarithm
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
open SigmaRecover (motion weight)
open SigmaJacobianPlane (coord eval_coord)
open SigmaDouble

abbrev tangentAt (r z : ℕ → ℕ) (P Q : Partial l) :=
  coord (variableAt u r) P Q (variableAt u z)

lemma integral (f : Window a q r b P Q) (e : Window b r z c P₁ Q₁)
    (s : x∈belongs l a q) (h : x∈ringAt l) :
    tangentAt r z P Q x ∈ place u z := by
  obtain ⟨t,g,n,k⟩ := clear_table h
  have v := clear_third f e (contains f e.next) (mul_mem (const_inside g) s)
    (nat_mem l z) k
  have m : tangentAt r z P Q t=0 := (tangentAt r z P Q).map_algebraMap ⟨_,g⟩
  rw [jac,←eval_coord] at v
  change tangentAt r z P Q (t*x)∈place u z at v
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,m,mul_zero,add_zero] at v
  simpa only [inv_mul_cancel_left₀ n] using mul_mem (e.constant_inv g) v

lemma stable (f : Window a q r b P Q) (e : Window b r z c P₁ Q₁)
    (s : x∈belongs l a q) (t : x∈ringAt l) (h : x/variableAt u z∈place u z) :
    tangentAt r z P Q x/variableAt u z∈place u z := by
  by_cases n : x=0
  · rw [n,map_zero,zero_div];exact zero_mem _
  have m : tangentAt r z P Q (variableAt u z)=0 := by
    rw [tangentAt,eval_coord,mul_comm (Q (variableAt u z)),sub_self,mul_zero]
  have v := integral f e (div_mem s (contains f e.next))
    (fall_table e.prime (oust e.prime n h) t)
  rw [div_eq_mul_inv,Derivation.leibniz,Derivation.leibniz_inv,m,smul_zero,smul_zero,
    zero_add,smul_eq_mul,mul_comm,←div_eq_mul_inv] at v
  exact v

#print axioms integral
#print axioms stable
end
end SigmaLogarithm
