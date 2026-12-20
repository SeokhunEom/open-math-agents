import SigmaCargoDependence

/-! Two critical values of the divisor-sum transition at fixed product of the squared roots. -/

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
variable {w x a y b c N M r s t u v k j h m n : ℕ}
open SigmaCargo (G)

def out {F : Type} [CommRing F] (x a c : F) := c*G x*G a-1

def hinge {F : Type} [CommRing F] (x a : F) := 2*(x+a)+x*a+1

def cut {F : Type} [CommRing F] (z : Bool) (x a : F) := if z then hinge x a else a-x

def grad {F : Type} [CommRing F] (z : Bool) (x a : F) := if z then 2*(a-x) else a+x

def charge {F : Type} [CommRing F] (x a c : F) := c*(a-x)*hinge x a

def disc {F : Type} [CommRing F] (z : Bool) (c u : F) :=
  if z then 3*c*(u-1)^2-4 else (c*(u^2+u+1)-1)^2-4*c*u

section
variable {F : Type} [CommRing F] {x a c : F}

lemma identity (x a c : F) : disc true c (x*a) = 4*out x a c-c*hinge x a^2 := by
  simp only [disc,ite_true,out,hinge,G]
  ring

lemma double (x c : F) : disc false c (x*x)=out x x c*(c*(x^2-x+1)^2-1) := by
  simp only [disc,Bool.false_eq_true,ite_false,out,G]
  ring

lemma vanishes (z : Bool) (e : out x a c=0) (d : cut z x a=0) :
    disc z c (x*a)=0 := by
  cases z
  · have l : a=x := sub_eq_zero.mp d
    subst a
    rw [double,e,zero_mul]
  change hinge x a=0 at d
  rw [identity,e,d]
  ring
end

#print axioms identity
#print axioms double
#print axioms vanishes
end
end SigmaDuet
