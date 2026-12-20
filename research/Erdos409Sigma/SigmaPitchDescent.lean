import SigmaPitchEigen

/-! Constants in a one-dimensional algebraic extension already belong to the algebraic closure of its base. -/

namespace SigmaPitch
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank (cross cast_cross ord_strict unit_of unit_nat fee_bound ld at_fixed
  ld_div ld_pow profit ord_prod select_bound)
open SigmaTall (PowerPart exists_part switch_val)
open SigmaRank (ld_mul)
open IntermediateField
variable {K : Type} [Field K] [CharZero K] {s : ℚ} {q r a z : K}
variable (δ : Derivation ℚ K K)
open Finset
open OAI.NumberTheory.Transcendence.FieldDerivation
variable {E : IntermediateField ℚ K} {c : K}

def based (h : ∀ x∈E,δ x=0) : Derivation E K K where
  toLinearMap := linear δ h
  map_one_eq_zero' := δ.map_one_eq_zero
  leibniz' := δ.leibniz

lemma dependent (h : r∈(E.adjoinSet {q}).acl) : ¬AlgebraicIndependent E (pair q r) := by
  intro a
  have k := (ai_sum_iff'.mp (show AlgebraicIndependent E
    (Sum.elim (fun _ : Unit => q) (fun _ : Unit => r)) from a)).2
  rw [Set.range_const,algebraicIndependent_unique_type_iff] at k
  exact k (mem_acl.mp h)

lemma descent (h : ∀ x∈E,δ x=0) (n : δ q≠0) (m : r∈(E.adjoinSet {q}).acl) (p : δ r=0) :
    r∈E.acl := by
  by_contra v
  have f : Transcendental E r := fun a => v (mem_acl.mpr a)
  have g : Transcendental (adjoin E {r}) q := by
    intro i
    apply n
    exact deriv_zero_of_isAlgebraic_adjoin (D:=based δ h) i (by
      rintro _ (e : _∈({r} : Set K))
      rw [Set.mem_singleton_iff.mp e]
      exact p)
  apply dependent m
  unfold pair
  apply ai_sum_comm.mpr
  apply ai_sum_iff.mpr
  rw [Set.range_const,algebraicIndependent_unique_type_iff,algebraicIndependent_unique_type_iff]
  exact ⟨f,g⟩

#print axioms based
#print axioms dependent
#print axioms descent
end
end SigmaPitch
