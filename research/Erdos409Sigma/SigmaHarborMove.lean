import SigmaReefDichotomy

/-! Priority for a full unit of income makes a zero-charge addition possible only before such a unit. -/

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

def Cheap (_l : Tendsto M u atTop) (C : ℝ) (E : IntermediateField ℚ (U u)) (z : U u) (p : ℝ) :=
  ∃ v∈line E z,z∈line E v ∧ ∀ᶠ i in u,height (v.rep i)≤ C*(p*rate M i)

structure Move (l : Tendsto M u atTop) (C : ℝ) (E : IntermediateField ℚ (U u))
    (z : U u) (p : ℝ) : Prop where
  paid : Credit l E z p
  priority : Full l E → p=1
  free : p=0 → Full l (E.adjoinSet {z})
  store : 0< p → p<1 → Cheap l C E z p

def Done (l : Tendsto M u atTop) (C : ℝ) (E : IntermediateField ℚ (U u)) :=
  ¬∃ z p,Move l C E z p

lemma Done.full (h : Done l C E) : ¬ Full l E := by
  rintro ⟨x,k⟩
  exact h ⟨x,1,k,fun _ => rfl,fun p => (one_ne_zero p).elim,fun _ v => (lt_irrefl _ v).elim⟩

lemma Done.extra (h : Done l C E) : ¬ Extra l E := by
  rintro ⟨x,k,d⟩
  exact h ⟨x,0,k,fun q => (h.full q).elim,fun _ => d,fun e => (lt_irrefl _ e).elim⟩

lemma Done.quiet (h : Done l C E) (k : Credit l E z p) (e : 0< p) : ¬Cheap l C E z p :=
  fun b => h ⟨z,p,k,fun f => (h.full f).elim,fun t => (e.ne' t).elim,fun _ _ => b⟩

#print axioms Cheap
#print axioms Move
#print axioms Done
#print axioms Done.full
#print axioms Done.extra
#print axioms Done.quiet
end
end SigmaHarbor
