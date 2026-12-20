import SigmaReefOptions
import SigmaReefFallback

/-! Three choices suffice for all places simultaneously, regardless of the polynomial height exponent. -/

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

def menu (i j : Chart w) : Slot → Chart w
  | none => .base
  | some .base => i
  | some .right => j
  | some .top => .base

def Offers (x a c y : ℕ) (e : Slot → Chart w) :=
  ∀ v : Place ℚ,∃ t, due y v + fee (point (x:ℚ) a c (e t)) v ≤ log (v.abv (factor (x:ℚ) a c (e t)))

lemma offers (h : Row w M x a c y b) : ∃ e : Slot → Chart w,Offers x a c y e := by
  obtain ⟨i,f⟩ := special h
  obtain ⟨j,g⟩ := fallback h
  refine ⟨menu i j,fun v => ?_⟩
  cases v with
  | inf P =>
    have e : fee (x:ℚ) (.inf P)=0 := le_antisymm (penalty_le ..) (penalty_nonneg ..)
    exact ⟨none,by rw [at_infinity,menu,point,factor,e,map_one,Real.log_one,zero_add]⟩
  | fin P =>
    rw [at_prime]
    by_cases k : 0< ord P (y:ℤ)
    · exact ⟨some .base,f P k⟩
    by_cases b : P.abv (x:ℚ)=1
    · refine ⟨none,?_⟩
      rw [menu,point,factor,fee_zero (v:=P.place) b,add_zero,map_one,Real.log_one]
      exact le_of_not_gt k
    exact ⟨some .right,g P (le_of_not_gt k) b⟩

#print axioms menu
#print axioms Offers
#print axioms offers
end
end SigmaReef
