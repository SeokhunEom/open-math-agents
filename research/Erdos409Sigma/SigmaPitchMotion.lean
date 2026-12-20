import SigmaPitchChord

/-! Derivatives fixing the source and power ratio move all three entries at prescribed rates. -/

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

def motion (q : K) (δ : Derivation ℚ K K) := q • δ

lemma dlog (hq : q≠0) (hr : r≠0) (ha : a≠0)
    (h : δ (a*(q*r)^2)=0) (c : δ (chord s q r)=0) :
    ld δ a= -2*(1+(s:K))*ld δ q ∧ ld δ r=(s:K)*ld δ q := by
  have f := (deriv_chord δ hq hr).mp c
  exact ⟨SigmaIncline.relative δ hq hr ha h f,f⟩

lemma normalized (hq : q≠0) (hr : r≠0) (ha : a≠0)
    (h : δ (a*(q*r)^2)=0) (c : δ (chord s q r)=0) (v : δ q=1) :
    motion q δ a=(-2*(1+s)) • a ∧ motion q δ q=q ∧ motion q δ r=s • r := by
  obtain ⟨p,e⟩ := dlog δ hq hr ha h c
  rw [ld,ld,div_eq_iff ha,v] at p
  rw [ld,ld,div_eq_iff hr,v] at e
  simp only [motion,Derivation.smul_apply,smul_eq_mul,v,p,e,Rat.smul_def,Rat.cast_mul,
    Rat.cast_neg,Rat.cast_ofNat,Rat.cast_add,Rat.cast_one]
  refine ⟨?_,mul_one _,?_⟩ <;> field_simp

#print axioms dlog
#print axioms normalized
end
end SigmaPitch
