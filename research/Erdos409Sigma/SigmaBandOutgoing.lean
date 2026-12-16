import SigmaBandUnit
import SigmaBandRegular
import SigmaBandImplicit

/-! A short function algebraic over the old base must be constant. -/

namespace SigmaBand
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
open SigmaTables (Broad constants plain atIndex)
open SigmaSharp (Rule Fits Predicts Row matchesRow narrow)
open SigmaCofactor (start RareList rare_empty)
open SigmaSieve (Chain)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
open SigmaTables (listed ringAt allowed)
variable {a q b r z c p N₁ : ℕ → ℕ} {x y t w : U u} {m d : ℕ}
open SigmaPlace (Window place mem_place prime_nz clear_mk)
open SigmaSharp (belongs)
open SigmaTables (Partial)
open Polynomial
variable {P Q : Partial l} {s : U u} {F : IntermediateField (constants l) (U u)}
open SigmaPlace (tangent fall_table no_inverse fall_mem)
open SigmaTables (bounded)
open SigmaTables (jac)
open SigmaSharp (source_mem zero_partials coordinates den_le_height log_abs num_nonneg price)
open SigmaGenericPair (pair)
open SigmaLocalization (fractions)
open ArithmeticJacobian SigmaSum
open SigmaExcess (split_height den_eq)
variable {δ η : ℝ} {P₁ Q₁ : Partial l}

lemma outgoing (f : Window a q r b P Q) (m : slack u N a q r)
    (c : cap u N a) (i : x∈belongs l a q) (d : 4*δ<1) (h : narrowAt u N δ x)
    (g : IsAlgebraic (adjoin (constants l) {variableAt u q}) x) : x∈constants l := by
  have k : P x=0 := by
    apply deriv_zero_of_isAlgebraic_adjoin g
    intro y v
    rw [Set.mem_singleton_iff.mp v]
    exact f.basis.2.1
  apply zero_partials f.basis (mem_acl.mp i) k
  by_contra z
  have j : variableAt u r*Q x=jac P Q (variableAt u r) (variableAt u a) x := by
    rw [jac,show P (variableAt u a)=1 from f.basis.1,
      show Q (variableAt u a)=0 from f.basis.2.2.1,one_mul,zero_mul,sub_zero]
  have n := mul_ne_zero (prime_nz f.prime) z
  have t := (local_unit f (bracket f m i d h (source_mem l a q true) c j n)).2
  apply no_inverse f.prime
  simpa only [mul_inv,mul_assoc,inv_mul_cancel₀ z,mul_one] using mul_mem t (regular_Q f g)

#print axioms outgoing
end
end SigmaBand
