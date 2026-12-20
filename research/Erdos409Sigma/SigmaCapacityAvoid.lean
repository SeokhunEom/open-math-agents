import SigmaCapacityTangent

/-! A strict saving below the quadratic cost keeps the previous base transcendental at the next prime. -/

namespace SigmaCapacity
open SigmaPlace hiding Window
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

lemma Window.tangent_table (f : Window a q r b P Q) (s : x∈belongs l a q) (h : x∈ringAt l) :
    tangent r P Q x∈place u r := by
  obtain ⟨t,g,n,k⟩ := clear_table h
  have v := f.tangent_integral (mul_mem (const_inside g) s) k
  have m : tangent r P Q t=0 := (tangent r P Q).map_algebraMap ⟨_,g⟩
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,m,mul_zero,add_zero] at v
  simpa only [inv_mul_cancel_left₀ n] using mul_mem (f.constant_inv g) v

open Polynomial

lemma Window.stable (f : Window a q r b P Q) (s : x∈belongs l a q) (t : x∈ringAt l)
    (h : x/variableAt u r∈place u r) :
    tangent r P Q x/variableAt u r∈place u r := by
  by_cases n : x=0
  · rw [n,map_zero,zero_div];exact zero_mem _
  have e : tangent r P Q (variableAt u r) = 0 := by
    rw [tangent,SigmaJacobianPlane.eval_coord,mul_comm (Q (variableAt u r)),sub_self,mul_zero]
  have v := f.tangent_table (div_mem s f.next)
    (fall_table f.prime (oust f.prime n h) t)
  rw [div_eq_mul_inv,Derivation.leibniz,Derivation.leibniz_inv,e,smul_zero,smul_zero,
    zero_add,smul_eq_mul,mul_comm,←div_eq_mul_inv] at v
  exact v

lemma Window.derive (f : Window a q r b P Q) (p : Polynomial (constants l))
    (h : aeval (variableAt u q) p/variableAt u r ∈ place u r) :
    aeval (variableAt u q) (derivative p)/variableAt u r ∈ place u r := by
  have z : variableAt u q ∈ belongs l a q := source_mem l a q false
  have e : aeval (variableAt u q) p∈belongs l a q := by
    clear h
    induction p using Polynomial.induction_on' with
    | add _ _ a b => rw [map_add];exact add_mem a b
    | monomial n a =>
      rw [aeval_monomial]
      exact mul_mem ((belongs l _ _).algebraMap_mem a) (pow_mem z _)
  have s := f.stable e (table_eval l q p) h
  rw [Derivation.map_aeval,smul_eq_mul,mul_comm,mul_div_assoc] at s
  simpa only [inv_mul_cancel_left₀ f.unit.1] using mul_mem f.unit.2 s

variable (f : Window a q r b P Q)
include f

theorem Window.avoid (p : Polynomial (constants l)) (n : p≠0) :
    aeval (variableAt u q) p/variableAt u r ∉ place u r := by
  intro s
  by_cases h : p.natDegree=0
  · rw [eq_C_of_natDegree_eq_zero h] at n s
    rw [aeval_C] at s
    have j : p.coeff 0≠0 := fun z => n (by rw [z,map_zero])
    have g : (p.coeff 0 : U u)≠0 := Subtype.coe_ne_coe.mpr j
    apply no_inverse f.prime
    change (p.coeff 0 : U u)/variableAt u r∈place u r at s
    simpa only [div_eq_mul_inv,inv_mul_cancel_left₀ g] using
      mul_mem (f.constant_inv (p.coeff 0).property) s
  exact Window.avoid (derivative p) (derivative_ne_zero.mpr h) (f.derive p s)
termination_by p.natDegree
decreasing_by exact natDegree_derivative_lt h

#print axioms Window.tangent_table
#print axioms Window.stable
#print axioms Window.derive
#print axioms Window.avoid
end
end SigmaCapacity
