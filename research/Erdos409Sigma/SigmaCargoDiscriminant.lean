import SigmaCargoCritical

/-! Eliminate the critical prime by a homogeneous quartic in the two invariants. -/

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

def hom {T : Type} [CommRing T] (u v s : T) :=
  12*(u^2-u*v+v^2)^2-52*(u^3+v^3)*s+96*(u^2*v+u*v^2)*s+
  84*(u^2+v^2)*s^2-39*u*v*s^2-60*(u+v)*s^3+16*s^4

lemma homogenize {T : Type} [CommRing T] (u v s : T) :
    s^4*disc u v=hom (s*u) (s*v) s := by
  unfold disc hom
  ring

set_option maxHeartbeats 800000 in
lemma eliminate {T : Type} [CommRing T] (x : T) :
    hom (x+2) (x^3*(2*x+1)) (2*(x^2+x+1)^2)=0 := by
  unfold hom
  ring

lemma common {T : Type} [Field T] {x a c : T} (e : out x a c=0) (h : cross x a=0)
    (h2 : (2:T)≠0) : disc c (c*(a*x^2))=0 := by
  have z := vanish e h
  have q : 2*(x^2+x+1)^2*(c*(a*x^2))=x^3*(2*x+1) := by
    unfold cross at h
    linear_combination a*x^2*z-x^2*h
  apply mul_left_cancel₀ (pow_ne_zero 4 (den e h2))
  rw [mul_zero,homogenize,z,q,eliminate]

#print axioms homogenize
#print axioms eliminate
#print axioms common
end
end SigmaCargo
