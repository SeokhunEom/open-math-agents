import SigmaHarborClosed

/-! Recover both factors and the next state in the two simpler types of transition. -/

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

lemma Closed.first (h : Closed l E) (g : Single u w M x a c y b)
    (t : N u a*N u x^2∈E) (m : N u c∈E) :
    N u x∈E ∧ N u a∈E ∧ N u b*N u y^2∈E := by
  have z := h.single g t m
  have d : N u x≠0 := prime_nz (g.mono fun _ e => e.px)
  have e := E.div_mem t (pow_mem z 2)
  rw [mul_div_cancel_right₀ _ (pow_ne_zero _ d)] at e
  refine ⟨z,e,?_⟩
  rw [SigmaCargo.advance (L:=id) (V:=M) g,SigmaCargo.out]
  exact sub_mem (mul_mem (mul_mem m (add_mem e (one_mem _)))
    (add_mem (add_mem (pow_mem z _) z) (one_mem _))) (one_mem _)

lemma Closed.second (h : Closed l E) (g : Double u w M x a c y b)
    (t : (N u x*N u a)^2∈E) (m : N u c∈E) :
    N u x∈E ∧ N u a∈E ∧ N u b*N u y^2∈E := by
  have p : N u x*N u a∈E := h.acl.le (mem_acl.mpr (IsAlgebraic.of_pow
    (by decide : 0<2) (mem_acl.mp (le_acl _ t))))
  have z := h.double g p m
  have d : N u x≠0 := prime_nz (g.mono fun _ e => e.px)
  have e := E.div_mem p z
  rw [mul_div_cancel_left₀ _ d] at e
  have v := N_eq (g.mono fun _ k => k.eq)
  rw [N_add,SigmaRank.eval_state,one,N_mul,N_mul,SigmaCargo.liftG,SigmaCargo.liftG] at v
  refine ⟨z,e,?_⟩
  rw [eq_sub_of_add_eq v,SigmaCargo.G,SigmaCargo.G]
  repeat' first | assumption | apply add_mem | apply sub_mem | apply pow_mem | apply mul_mem | apply one_mem

#print axioms Closed.first
#print axioms Closed.second
end
end SigmaHarbor
