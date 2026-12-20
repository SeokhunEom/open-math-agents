import SigmaDuetOrders

/-! Four choices of logarithmic derivatives including the two kinds of critical cut. -/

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
variable {w x a y b c N M r s t u v k j m n : ℕ}
open SigmaCargo (G)
open SigmaCargo (Chart)

def point {T : Type} [Field T] (x a c : T) : Chart w → T
  | .base => x
  | .other => a
  | .next => out x a c
  | .critical z j k => cut z x a^(k.val+1)/disc z c (x*a)^(j.val+1)

def factor {T : Type} [Field T] (x a c : T) : Chart w → T
  | .base => 1
  | .other => -1
  | .next => -charge x a c/out x a c
  | .critical z _ k => -((k.val+1:ℕ):T)*grad z x a/cut z x a

lemma cast_disc (p : 0< c) (h : 256 ≤ x*a) (z : Bool) :
    disc z (c:ℚ) ((x:ℚ)*a)=(I z c (x*a):ℚ) := by
  have t := congrArg (Int.cast (R:=ℚ)) (invariant p h z).1
  cases z <;> simpa [disc] using t.symm

lemma cast_cut (p : 0< x) (h : x< a) (z : Bool) : cut z (x:ℚ) a=(A z x a:ℚ) := by
  have t := congrArg (Int.cast (R:=ℚ)) (measures p h z).1
  cases z <;> simpa [cut,hinge] using t.symm

lemma cast_grad (p : 0< x) (h : x< a) (z : Bool) : grad z (x:ℚ) a=(B z x a:ℚ) := by
  have t := congrArg (Int.cast (R:=ℚ)) (measures p h z).2.1
  cases z <;> simpa [grad] using t.symm

lemma cast_charge (x a c : ℕ) : charge (x:ℚ) a c = (charge (x:ℤ) a c:ℤ) := by
  simp [charge,hinge]

lemma price_pos (h : x< a) (v : 0< c) : 0< charge (x:ℤ) a c := by
  have f : 0<(a:ℤ)-x := sub_pos.mpr (by exact_mod_cast h)
  unfold charge hinge
  positivity

#print axioms cast_disc
#print axioms cast_cut
#print axioms cast_grad
#print axioms cast_charge
#print axioms price_pos
end
end SigmaDuet
