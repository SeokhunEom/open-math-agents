import SigmaCargoUnit

/-! Relative logarithmic derivatives with the input and the weight held fixed. -/

namespace SigmaCargo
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

section
variable {K : Type} [Field K] [CharZero K] {x a c : K}
variable (δ : Derivation ℚ K K)

lemma diff_out (hx : x≠0) (ha : a≠0) (fixed : δ (a*x^2)=0) (h : δ c=0) :
    δ (out x a c)=c*cross x a*ld δ x := by
  rw [show out x a c=c*(SigmaRank.nextVal x a+1)-1 by unfold out SigmaRank.nextVal;ring]
  simp only [map_sub,map_add,δ.leibniz,δ.map_one_eq_zero,smul_eq_mul,h,
    SigmaRank.next_diff δ hx ha fixed]
  ring

lemma diff_cut (h : δ c=0) (z : Bool) (x : K) :
    δ (cut z x c)=grad z x c*δ x := by
  cases z <;>
    simp only [cut,grad,ite_true,Bool.false_eq_true,ite_false,map_add,map_sub,δ.leibniz,
      δ.leibniz_pow,smul_eq_mul,nsmul_eq_mul,h] <;>
    norm_num [show δ 2=0 by simpa using δ.map_natCast 2,
      show δ 3=0 by simpa using δ.map_natCast 3] <;> ring

lemma diff_disc {v : K} (h : δ c=0) (l : δ v=0) : δ (disc c v)=0 := by
  unfold disc
  simp only [map_add,map_sub,δ.leibniz,δ.leibniz_pow,smul_eq_mul,nsmul_eq_mul,h,l]
  norm_num [show δ 12=0 by simpa using δ.map_natCast 12,
    show δ 52=0 by simpa using δ.map_natCast 52,
    show δ 96=0 by simpa using δ.map_natCast 96,
    show δ 84=0 by simpa using δ.map_natCast 84,
    show δ 39=0 by simpa using δ.map_natCast 39,
    show δ 60=0 by simpa using δ.map_natCast 60,
    show δ 16=0 by simpa using δ.map_natCast 16]

lemma diff_point (ok : ∀ j : Chart w, point x a c j≠0) (fixed : δ (a*x^2)=0) (h : δ c=0) (j : Chart w) :
    ld δ (point x a c j)=factor x a c j*ld δ x := by
  have hx : x≠0 := ok .base
  have ha : a≠0 := ok .other
  cases j with
  | base => rw [point,factor,one_mul]
  | other => exact at_fixed δ hx ha fixed
  | next =>
    rw [point,factor,ld,diff_out δ hx ha fixed h]
    ring
  | critical z j k =>
    have n := ok (.critical z j k)
    rw [point] at n
    have cn : cut z x c≠0 := by
      intro h
      apply n
      rw [h,zero_pow (by omega),zero_div]
    have dn : disc c (c*(a*x^2))≠0 := by
      intro h
      apply n
      rw [h,zero_pow (by omega),div_zero]
    have zz : ld δ (disc c (c*(a*x^2)))=0 := by rw [ld,diff_disc δ h (by rw [δ.leibniz,h,fixed,smul_zero,smul_zero,add_zero]),zero_div]
    rw [point,factor,ld_div δ (pow_ne_zero _ dn) (pow_ne_zero _ cn),ld_pow δ cn,ld_pow δ dn,
      zz,mul_zero,sub_zero,ld,diff_cut δ h,ld]
    field_simp
end

#print axioms diff_cut
#print axioms diff_disc
#print axioms diff_out
#print axioms diff_point
end
end SigmaCargo
