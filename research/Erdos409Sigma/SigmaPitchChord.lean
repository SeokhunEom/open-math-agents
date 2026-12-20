import SigmaPitchIncome

/-! A rational logarithmic slope is exactly the constancy of one power ratio. -/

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

def chord {K : Type} [Field K] (s : ℚ) (q r : K) := r^s.den/q^s.num

omit [CharZero K] in
lemma invariant (hq : q≠0) (hr : r≠0) : chord s q r≠0 :=
  div_ne_zero (pow_ne_zero _ hr) (zpow_ne_zero _ hq)

lemma integer_power (hq : q≠0) (m : ℤ) :
    ld δ (q^m)=m*ld δ q := by
  cases m with
  | ofNat n => simpa only [Int.ofNat_eq_natCast,zpow_natCast,Int.cast_natCast] using ld_pow δ hq n
  | negSucc n =>
    rw [Int.negSucc_eq,zpow_neg,←Nat.cast_succ,zpow_natCast,←one_div,ld_div δ (pow_ne_zero _ hq) one_ne_zero,
      ld_pow δ hq,Int.cast_neg,Int.cast_natCast]
    have e : ld δ 1=0 := by rw [ld,δ.map_one_eq_zero,zero_div]
    rw [e,zero_sub,neg_mul]

lemma deriv_chord (hq : q≠0) (hr : r≠0) :
    δ (chord s q r)=0 ↔ ld δ r=(s:K)*ld δ q := by
  have d : (s.den:K)≠0 := by exact_mod_cast s.den_ne_zero
  have k : (s:K)=(s.num:K)/s.den := (Rat.cast_def s)
  have v : ld δ (chord s q r)=0 ↔ δ (chord s q r)=0 := by
    rw [ld,div_eq_zero_iff,or_iff_left (invariant hq hr)]
  rw [←v]
  change ld δ (chord s q r)=0 ↔ _
  rw [chord,ld_div δ (zpow_ne_zero _ hq) (pow_ne_zero _ hr),ld_pow δ hr,
    integer_power δ hq,sub_eq_zero,k,div_mul_eq_mul_div,eq_div_iff d,mul_comm (ld δ r)]

omit [CharZero K] in
lemma recover {F : Type} [Field F] [Algebra F K] {E : IntermediateField F K}
    (n : q≠0) (hq : q∈E.acl) (h : chord s q r∈E.acl) : r∈E.acl := by
  have e : r^s.den∈E.acl := by
    simpa only [chord,div_mul_cancel₀ _ (zpow_ne_zero _ n)] using
      mul_mem h (zpow_mem hq s.num)
  exact mem_acl.mpr (IsAlgebraic.of_pow s.den_pos (mem_acl.mp e))

#print axioms invariant
#print axioms integer_power
#print axioms deriv_chord
#print axioms recover
end
end SigmaPitch
