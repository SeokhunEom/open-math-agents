import SigmaBothPlacesUnit

/-! Differentiation along the cofactor preserves reduction at the simple prime. -/

namespace SigmaBothPlaces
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
open SigmaLogarithm (tangentAt)
open SigmaJacobianPlane (coord eval_coord)
open SigmaDouble
variable (f : Window a q r b P Q)

include f

lemma integral
    (s : x∈belongs l a q) (h : x∈ringAt l) :
    tangentAt r b P Q x ∈ place u b := by
  obtain ⟨t,g,n,k⟩ := clear_table h
  have v := clear f f.output (mul_mem (const_inside g) s)
    (nat_mem l b) k
  have m : tangentAt r b P Q t=0 := (tangentAt r b P Q).map_algebraMap ⟨_,g⟩
  rw [jac,←eval_coord] at v
  change tangentAt r b P Q (t*x)∈place u b at v
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,m,mul_zero,add_zero] at v
  simpa only [inv_mul_cancel_left₀ n] using mul_mem (constant_inv f g) v

lemma stable
    (s : x∈belongs l a q) (t : x∈ringAt l) (h : x/variableAt u b∈place u b) :
    tangentAt r b P Q x/variableAt u b∈place u b := by
  by_cases n : x=0
  · rw [n,map_zero,zero_div];exact zero_mem _
  have m : tangentAt r b P Q (variableAt u b)=0 := by
    rw [tangentAt,eval_coord,mul_comm (Q (variableAt u b)),sub_self,mul_zero]
  have v := integral f (div_mem s f.output)
    (fall_table (prime f) (oust (prime f) n h) t)
  rw [div_eq_mul_inv,Derivation.leibniz,Derivation.leibniz_inv,m,smul_zero,smul_zero,
    zero_add,smul_eq_mul,mul_comm,←div_eq_mul_inv] at v
  exact v

#print axioms integral
#print axioms stable
end
end SigmaBothPlaces
