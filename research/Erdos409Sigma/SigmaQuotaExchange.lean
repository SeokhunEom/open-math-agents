import SigmaQuotaHull

/-! Every moving element of the one-dimensional extension generates the same algebraic closure. -/

namespace SigmaQuota
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta hiding ratio
open scoped Classical
open ArithmeticJacobian
open SigmaUltralog hiding source
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank (cross cast_cross ord_strict unit_of unit_nat fee_bound ld at_fixed
  ld_div ld_pow profit ord_prod select_bound)
open SigmaTall (PowerPart exists_part switch_val)
open SigmaPlace SigmaVolumeTest
open SigmaSpin (Vanishes local_unit)
open SigmaLocalization (valuation)
open SigmaLookup (rate rate_top)
open SigmaContact (source output G)
open SigmaIncline (Admits Mode local_price lift_options point ratio Split earn)
open SigmaPitch (enlarge Pays)
open SigmaEcho (Response Low Control Data Motion)
open IntermediateField
open OAI.NumberTheory.Transcendence.FieldDerivation
variable {u : Ultrafilter ℕ} {M a q r y b : ℕ → ℕ} {l : Tendsto M u atTop}
variable {x z w s : U u} {H E : IntermediateField ℚ (U u)}
variable {D : Derivation ℚ (U u) (U u)} {ε C : ℝ}

lemma nesting (h : z∈line E x) : line E z≤ line E x := by
  have e := acl_mono (adjoinSet_le_iff.mpr
    ⟨lower E x,Set.singleton_subset_iff.mpr h⟩)
  rwa [show (line E x).acl=line E x from acl_acl _] at e

lemma exchange (g : z∈line E x) (v : z∉E.acl) : line E z=line E x := by
  have b : x∈line E z := by
    by_contra e
    apply SigmaPitch.dependent g
    unfold SigmaPitch.pair
    apply ai_sum_comm.mpr
    apply ai_sum_iff.mpr
    rw [Set.range_const,algebraicIndependent_unique_type_iff,algebraicIndependent_unique_type_iff]
    exact ⟨fun h => v (mem_acl.mpr h),fun h => e (mem_acl.mpr h)⟩
  exact le_antisymm (nesting g) (nesting b)

lemma moves (f : ∀ t∈E,D t=0) (n : D z≠0) : z∉E.acl :=
  fun h => n (deriv_zero_of_isAlgebraic (SigmaPitch.based D f) (mem_acl.mp h))

#print axioms nesting
#print axioms exchange
#print axioms moves
end
end SigmaQuota
