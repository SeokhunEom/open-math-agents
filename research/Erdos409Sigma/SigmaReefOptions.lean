import SigmaReefCargo
import SigmaReefDuet
import SigmaAccordTransfer

/-! A single auxiliary option handles all places over the output prime. -/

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
variable {w x a y b c N M r s t u v k j m n : ℕ}

open SigmaQuota (Slot)
open SigmaIncline (Mode Admits)
open SigmaPitch (due at_infinity at_prime earnings)
open SigmaAccord (Chart Row Pays point factor)

lemma special (h : Row w M x a c y b) :
    ∃ i : Chart w,∀ P : FinPlace ℚ,0< ord P (y:ℤ) → Pays P x a c y i := by
  rcases h.caseOf with ⟨t,_,rfl,g⟩|g
  · have p : (x:ℚ)≠0 := by exact_mod_cast h.xp.ne'
    rcases g.active with rfl|f
    · exact ⟨.base,fun P pos => by simp [ord] at pos⟩
    by_cases d : y∣(cross (x:ℤ) (t:ℤ)).natAbs
    · obtain ⟨i,k⟩ := cargo f d
      refine ⟨.left i,fun P pos => ?_⟩
      rw [Pays,point,factor,Nat.cast_mul,mul_div_cancel_right₀ _ p]
      exact k P pos
    refine ⟨.left .next,fun P pos => ?_⟩
    rw [Pays,point,factor,Nat.cast_mul,mul_div_cancel_right₀ _ p]
    exact f.regular pos d
  by_cases d : y∣(SigmaDuet.charge (x:ℤ) (a:ℤ) (c:ℤ)).natAbs
  · obtain ⟨i,k⟩ := duet g d
    exact ⟨.right i,k⟩
  exact ⟨.right .next,fun _ pos => g.regular pos d⟩

#print axioms special
end
end SigmaReef
