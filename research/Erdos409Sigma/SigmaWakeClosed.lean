import SigmaWakeFull
import SigmaWakeDegree

/-! Impose closure simultaneously for every fixed rational polynomial and exponent. -/

namespace SigmaWake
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
open SigmaLookup (Short lookup)
open SigmaTri (cl)
variable {L : ℕ → ℕ} {T : Set (U u)} {m : ℕ} {d : I → U u} {h : I → ℝ}
open SigmaHarbor (Closed Restorable Compact Done)
variable {P : Polynomial ℚ}

structure Strong (l : Tendsto M u atTop) (E : IntermediateField ℚ (U u)) : Prop extends Closed l E where
  powers : ∀ {w k P q a y b},Transition u M w k P q a y b →
    N u a*N u q^k∈E → N u a∈E ∧ N u q∈E ∧ N u b*N u y^2∈E

lemma strong (h : Done l (2*C) E) (k : 2≤ C) (j : Uniform u M C)
    (t : (Base l : Set (U u))⊆E) : Strong l E.acl := by
  refine ⟨h.closed k j t,?_⟩
  intro w n P q a y b g x
  have r : N u q∈E.acl := by
    by_contra v
    exact h.full (g.full l x v)
  have m := E.acl.div_mem x (pow_mem r n)
  rw [mul_div_cancel_right₀ _ (pow_ne_zero _ g.qnz)] at m
  exact ⟨m,r,g.out m r⟩

#print axioms Strong
#print axioms strong
end
end SigmaWake
