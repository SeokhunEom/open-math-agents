import SigmaReefCases
import SigmaReefFree

/-! With a known square prime, the other square prime must be present or make a full contribution. -/

namespace SigmaReef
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
open SigmaAccord (Chart Row Pays point factor)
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

lemma substate (t : N u q≠0) (h : normal u x a q∈E.acl) (e : N u q∈E.acl) :
    N u a*N u x^2∈E.acl := by
  have v := E.acl.div_mem h (pow_mem e 2)
  rwa [normal,mul_pow,←mul_assoc,mul_div_cancel_right₀ _ (pow_ne_zero _ t)] at v

lemma left (l : Tendsto M u atTop) (g : Triples u w M x a q y b)
    (h : normal u x a q∈E.acl) (s : ¬Full l E) (e : N u q∈E.acl) :
    N u x∈E.acl ∧ N u a∈E.acl := by
  have t : N u q≠0 := prime_nz (g.mono fun _ p => p.pq)
  have m := substate t h e
  have d : N u (fun i => SigmaCargo.G (q i))∈E.acl := by
    rw [SigmaCargo.liftG,SigmaCargo.G]
    exact add_mem (add_mem (pow_mem e _) e) (one_mem _)
  have v : N u x∈E.acl := by
    by_contra z
    exact s (single (y:=y) (b:=b) (w:=w) l (g.mono fun _ p => p.cell) m d z)
  have k : N u x≠0 := prime_nz (g.mono fun _ p => p.px)
  have f := E.acl.div_mem m (pow_mem v 2)
  rw [mul_div_cancel_right₀ _ (pow_ne_zero _ k)] at f
  exact ⟨v,f⟩

lemma product (g : Triples u w M x a q y b) (h : normal u x a q∈E.acl)
    (t : N u a∈E.acl) : N u x*N u q∈E.acl := by
  have n : N u a≠0 := prime_nz (g.mono fun _ e => e.pa)
  have z := E.acl.div_mem h t
  rw [normal,mul_div_cancel_left₀ _ n] at z
  exact mem_acl.mpr (IsAlgebraic.of_pow (by decide : 0<2) (mem_acl.mp z))

#print axioms substate
#print axioms left
#print axioms product
end
end SigmaReef
