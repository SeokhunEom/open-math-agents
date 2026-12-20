import SigmaHarborGrid

/-! A closed position admits no one-dimensional balanced split into three unknown primes. -/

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

lemma no_fresh (h : Done l (2*C) E) (k : 2≤ C) (j : Uniform u M C)
    (t : (Base l : Set (U u))⊆E)
    (g : Cells u M a q r y b) (z : SigmaFerry.Fresh E a q r) : False := by
  have w := SigmaFerry.step g l
  obtain ⟨D,d,n⟩ := z.normalize
  have e := w.row z d n
  obtain ⟨ε,p,a₀⟩ := w.positive l z e d t
  obtain ⟨s,g,f,a⟩ := choose e d (g.check l) l j k z.fr z.fa p a₀.earns
  exact h.quiet ⟨w.short l,e.qnz,g.le,D,d,n,f⟩ g a

theorem all_three (h : Done l (2*C) E) (k : 2≤ C) (j : Uniform u M C)
    (t : (Base l : Set (U u))⊆E)
    (g : Cells u M a q r y b) (m : Triples u w M q a r y b)
    (e : normal u q a r∈E.acl) :
    N u a∈E.acl ∧ N u q∈E.acl ∧ N u r∈E.acl :=
  (SigmaReef.dichotomy l m e h.full h.extra).resolve_right (no_fresh h k j t g)

#print axioms no_fresh
#print axioms all_three
end
end SigmaHarbor
