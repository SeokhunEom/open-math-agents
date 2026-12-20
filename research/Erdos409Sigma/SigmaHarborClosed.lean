import SigmaHarborFresh
import SigmaHarborStop

/-! A terminal field simultaneously closes the ordinary, two-factor and three-factor transitions. -/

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
variable {C p : ℝ} {S : Set (U u)}

structure Closed (l : Tendsto M u atTop) (E : IntermediateField ℚ (U u)) : Prop where
  acl : E.acl=E
  single : ∀ {w x a c y b},Single u w M x a c y b →
    N u a*N u x^2∈E → N u c∈E → N u x∈E
  double : ∀ {w x a c y b},Double u w M x a c y b →
    N u x*N u a∈E → N u c∈E → N u x∈E
  triple : ∀ {w a q r y b},Cells u M a q r y b → Triples u w M q a r y b →
    normal u q a r∈E → N u a∈E ∧ N u q∈E ∧ N u r∈E ∧ N u b*N u y^2∈E

lemma Done.closed (h : Done l (2*C) E) (k : 2≤ C) (j : Uniform u M C)
    (t : (Base l : Set (U u))⊆E) : Closed l E.acl := by
  refine ⟨acl_acl _,?_,?_,?_⟩
  · intro w x a c y b g m v
    by_contra z
    exact h.full (SigmaReef.single l g m v z)
  · intro w x a c y b g m v
    by_contra z
    exact h.full (SigmaReef.double l g m v z)
  intro w a q r y b g m v
  obtain ⟨p,d,e⟩ := all_three h k j t g m v
  refine ⟨p,d,e,?_⟩
  rw [←(g.check l).eq,output,G,G]
  repeat' first | assumption | apply add_mem | apply sub_mem | apply pow_mem | apply mul_mem | apply one_mem

#print axioms Closed
#print axioms Done.closed
end
end SigmaHarbor
