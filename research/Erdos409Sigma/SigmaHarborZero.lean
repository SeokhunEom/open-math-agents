import SigmaHarborPath
import SigmaHarborSuccessor

/-! Zero charges inject into the finite set of full charges, apart from a possible last index. -/

namespace SigmaHarbor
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
open SigmaQuota (Slot)
open SigmaIncline (Mode Admits)
open SigmaPitch (due at_infinity at_prime earnings)
open SigmaReef (Credit Full Extra Triples Single Double)
open IntermediateField hiding normal
open SigmaLookup (rate rate_top Base)
open SigmaQuota (line Earns enters)
open SigmaPlace (prime_nz)
variable {u : Ultrafilter ℕ} {M x q r a c y b : ℕ → ℕ}
variable {w n k : ℕ} {E : IntermediateField ℚ (U u)} {l : Tendsto M u atTop}
variable {D : Derivation ℚ (U u) (U u)} {ε : ℝ}
open OAI.NumberTheory.Transcendence.FieldDerivation
variable {z v : U u}
open SigmaCargo (Pair normal normal_swap one)
open SigmaQuota (Cells)
open SigmaContact (G output)
open SigmaQuota (Uniform Row NewAxis)
open SigmaSequence (Fuel desk stage)
variable {I : Type} [LinearOrder I] [WellFoundedLT I]
variable {f : I → U u} {p : I → ℝ}
variable {C B : ℝ} {S : Set (U u)}

omit [WellFoundedLT I] in
lemma pred_finite (j : I) :
    {i | i< j ∧ ∀ t,i< t → ¬t< j}.Finite := by
  apply Set.Subsingleton.finite
  intro a f b g
  exact le_antisymm (le_of_not_gt fun t => g.2 a t f.1) (le_of_not_gt fun t => f.2 b t g.1)

lemma Path.zeros (h : Path l C S f p) (s : Summable p) : {i | p i=0}.Finite := by
  have t : {i : I | ¬∃ j,i< j}.Finite := by
    apply Set.Subsingleton.finite
    exact fun a m b n => le_antisymm (le_of_not_gt fun v => n ⟨a,v⟩)
      (le_of_not_gt fun v => m ⟨b,v⟩)
  refine (t.union ((high_finite s).biUnion (fun j _ => pred_finite j))).subset ?_
  intro i b
  by_cases e : ∃ j,i< j
  · obtain ⟨j,d,k⟩ := successor e
    have a : Full l (desk S f j) := by
      rw [next_desk d k]
      exact (h i).free b
    have r : 1≤ p j := ((h j).priority a).ge
    exact .inr (Set.mem_iUnion₂.mpr ⟨j,r,d,k⟩)
  exact .inl e

lemma Path.countable (h : Path l C S f p) (g : Fuel l S B) : Countable I := by
  have s := h.sum g
  apply Set.countable_univ_iff.mp
  refine (s.countable_support.union (h.zeros s).countable).mono ?_
  intro i _
  exact ne_or_eq (p i) 0

#print axioms pred_finite
#print axioms Path.zeros
#print axioms Path.countable
end
end SigmaHarbor
