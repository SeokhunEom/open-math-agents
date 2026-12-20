import SigmaDuetDerivative

/-! Every chosen coordinate records its logarithmic derivative using the same normalized direction. -/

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

lemma diff_point (ok : ∀ j : Chart w, point x a c j≠0) (fixed : δ (a*x)=0) (h : δ c=0) (j : Chart w) :
    ld δ (point x a c j)=factor x a c j*ld δ x := by
  have hx : x≠0 := ok .base
  have ha : a≠0 := ok .other
  cases j with
  | base => rw [point,factor,one_mul]
  | other => rw [point,factor,ld,right δ hx fixed];field_simp
  | next =>
    rw [point,factor,ld,diff_out δ hx fixed h]
    ring
  | critical z j k =>
    have n := ok (.critical z j k)
    rw [point] at n
    have cn : cut z x a≠0 := by
      intro h
      apply n
      rw [h,zero_pow (by omega),zero_div]
    have dn : disc z c (x*a)≠0 := by
      intro h
      apply n
      rw [h,zero_pow (by omega),div_zero]
    have zz : ld δ (disc z c (x*a))=0 := by rw [ld,diff_disc δ fixed h,zero_div]
    rw [point,factor,ld_div δ (pow_ne_zero _ dn) (pow_ne_zero _ cn),ld_pow δ cn,ld_pow δ dn,
      zz,mul_zero,sub_zero,ld,diff_cut δ hx fixed,ld]
    field_simp

#print axioms diff_point
end
end SigmaDuet
