import SigmaPitchMotion

/-! The prime direction determines the derivative on each entry. -/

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

lemma rigid (hq : q≠0) (hr : r≠0) (ha : a≠0)
    (h : δ (a*(q*r)^2)=0) (c : δ (chord s q r)=0) (v : δ q=0) :
    δ a=0 ∧ δ r=0 := by
  obtain ⟨f,g⟩ := dlog δ hq hr ha h c
  rw [ld,ld,v,zero_div,mul_zero,div_eq_zero_iff,or_iff_left ha] at f
  rw [ld,ld,v,zero_div,mul_zero,div_eq_zero_iff,or_iff_left hr] at g
  exact ⟨f,g⟩

lemma scale (hq : q≠0) {D : Derivation ℚ K K} (p : (δ-δ q • D) z=0) :
    ld δ z=ld (motion q D) z*ld δ q := by
  change δ z-δ q*D z=0 at p
  change δ z/z=q*D z/z*(δ q/q)
  rw [sub_eq_zero.mp p]
  calc
    _ = (δ q*D z/z)*(q/q) := by rw [div_self hq,mul_one]
    _ = _ := by ring

#print axioms rigid
#print axioms scale
end
end SigmaPitch
