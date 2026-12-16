import SigmaPlaceClearing

/-! Divisibility by the next base passes to the derivative of a polynomial in the current base. -/

namespace SigmaPlace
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
open Polynomial
open SigmaSharp
open SigmaTables (Broad plain constants axes Partial Surface input atIndex listed allowed ringAt jac)
open SigmaThreeMin (Step)
open SigmaGenericPair (pair)
variable {u : Ultrafilter ℕ} {N a q b r z c m : ℕ → ℕ} {l : Tendsto N u atTop}
variable {x y w t : U u} {P Q D : Partial l} {i k n d : ℕ}

lemma oust (p : ∀ᶠ i in u,(r i).Prime) (n : x≠0)
    (h : x/variableAt u r∈place u r) : x⁻¹∉place u r := by
  intro b
  apply no_inverse p
  simpa only [div_eq_mul_inv,inv_mul_cancel_left₀ n] using mul_mem b h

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

lemma table_eval (l : Tendsto N u atTop) (q : ℕ → ℕ) (p : Polynomial (constants l)) :
    aeval (variableAt u q) p∈ringAt l := by
  induction p using Polynomial.induction_on' with
  | add _ _ h k => rw [map_add];exact add_mem h k
  | monomial n a =>
    rw [aeval_monomial]
    exact mul_mem ((ringAt l).algebraMap_mem a)
      (pow_mem (SigmaTables.includes (nat_mem l q)) n)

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

#print axioms Window.stable
#print axioms Window.derive
end
end SigmaPlace
