import SigmaTallPrice

/-! An arbitrary fixed multiplier in the prime-pair transition. Two equations detect all critical reductions. -/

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
variable {w x a y b c N M r s t u v k j h m n : ℕ}

def out {T : Type} [CommRing T] (x a c : T) := c*(a+1)*(x^2+x+1)-1

def cut {T : Type} [CommRing T] (z : Bool) (x c : T) :=
  if z then x^2+3*x+1 else 2*c*(x^2+x+1)^2-x-2

def grad {T : Type} [CommRing T] (z : Bool) (x c : T) :=
  if z then 2*x+3 else 4*c*(x^2+x+1)*(2*x+1)-1

def disc {T : Type} [CommRing T] (u v : T) :=
  12*(u^2-u*v+v^2)^2-52*(u^3+v^3)+96*(u^2*v+u*v^2)+84*(u^2+v^2)-39*u*v-60*(u+v)+16

section
variable {T : Type} [Field T] {x a c : T}

lemma vanish (e : out x a c=0) (h : cross x a=0) :
    2*(x^2+x+1)^2*c = x+2 := by
  unfold out at e
  unfold cross at h
  linear_combination (x+2)*e+c*(x^2+x+1)*h

lemma simple (e : out x a c=0) (h : cross x a=0)
    (h3 : (3:T)≠0) (h5 : (5:T)≠0) :
    ∃ z : Bool, cut z x c=0 ∧ grad z x c≠0 := by
  have d := vanish e h
  by_cases z : 4*c*(x^2+x+1)*(2*x+1)-1=0
  · have t : x^2+3*x+1=0 := by
      apply mul_left_cancel₀ h3
      linear_combination (x^2+x+1)*z-2*(2*x+1)*d
    refine ⟨true,t,?_⟩
    simp only [grad,ite_true]
    intro u
    apply h5
    linear_combination (2*x+3)*u-4*t
  refine ⟨false,?_,z⟩
  simp only [cut,Bool.false_eq_true,ite_false]
  linear_combination d

lemma den (e : out x a c=0) (h2 : (2:T)≠0) : 2*(x^2+x+1)^2≠0 := by
  have k : x^2+x+1≠0 := by
    intro h
    simp [out,h] at e
  exact mul_ne_zero h2 (pow_ne_zero _ k)
end

#print axioms vanish
#print axioms simple
#print axioms den
end
end SigmaCargo
