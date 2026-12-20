import SigmaDuetUnit

/-! The two roots vary in opposite logarithmic directions with their product fixed. -/

namespace SigmaDuet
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
variable {w : ℕ}
open SigmaCargo (G)
open SigmaCargo (Chart)
variable {K : Type} [Field K] [CharZero K] {x a c : K}
variable (δ : Derivation ℚ K K)

lemma left (hx : x≠0) : δ x=x*ld δ x := by rw [ld];field_simp

lemma right (hx : x≠0) (fixed : δ (a*x)=0) : δ a= -a*ld δ x := by
  rw [δ.leibniz,smul_eq_mul,smul_eq_mul] at fixed
  apply mul_left_cancel₀ hx
  rw [left δ hx] at fixed
  linear_combination fixed

lemma diff_out (hx : x≠0) (fixed : δ (a*x)=0) (h : δ c=0) :
    δ (out x a c)= -charge x a c*ld δ x := by
  simp only [out,G,map_sub,map_add,δ.leibniz,δ.leibniz_pow,δ.map_one_eq_zero,h,
    smul_eq_mul,nsmul_eq_mul]
  rw [left δ hx,right δ hx fixed]
  unfold charge hinge
  ring

lemma diff_cut (hx : x≠0) (fixed : δ (a*x)=0) (z : Bool) :
    δ (cut z x a)= -grad z x a*ld δ x := by
  have m : δ 2=0 := by simpa using δ.map_natCast 2
  cases z <;> simp only [cut,grad,hinge,ite_true,Bool.false_eq_true,ite_false,
    map_sub,map_add,δ.leibniz,δ.map_one_eq_zero,m,smul_eq_mul] <;>
    rw [left δ hx,right δ hx fixed] <;> ring

lemma diff_disc (fixed : δ (a*x)=0) (h : δ c=0) (z : Bool) : δ (disc z c (x*a))=0 := by
  rw [mul_comm x a]
  have t (u : K) (e : δ u=0) : δ (disc z c u)=0 := by
    unfold disc
    split <;> simp only [map_sub,map_add,δ.leibniz,δ.leibniz_pow,δ.map_one_eq_zero,e,h,
      smul_eq_mul,nsmul_eq_mul] <;>
      norm_num [show δ 3=0 by simpa using δ.map_natCast 3,show δ 4=0 by simpa using δ.map_natCast 4]
  exact t _ fixed

#print axioms left
#print axioms right
#print axioms diff_out
#print axioms diff_cut
#print axioms diff_disc
end
end SigmaDuet
