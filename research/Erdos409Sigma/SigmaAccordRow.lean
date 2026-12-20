import SigmaDuetDirection

/-! Represent the ordinary and the paired step on the same product fiber. -/

namespace SigmaAccord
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

structure Row (w N x a c y b : ℕ) : Prop where
  px : x.Prime
  xbig : 256< x
  xa : x< a
  cp : 0< c
  yp : 0< y
  caseOf : (∃ t,1< t ∧ a=t*x ∧ SigmaCargo.Row w N x t c y b) ∨ SigmaDuet.Cell w N x a c y b

lemma single (g : SigmaCargo.Row w N x a c y b) (t : 1< a) : Row w N x (a*x) c y b :=
  ⟨g.px,g.xbig,by simpa using Nat.mul_lt_mul_of_pos_right t g.xp,g.cp,g.yp,
    .inl ⟨a,t,rfl,g⟩⟩

lemma paired (g : SigmaDuet.Cell w N x a c y b) : Row w N x a c y b :=
  ⟨g.px,g.xbig,g.xa,g.cp,g.yp,.inr g⟩

inductive Chart (w : ℕ) where
  | base
  | left (i : SigmaCargo.Chart w)
  | right (i : SigmaCargo.Chart w)
deriving DecidableEq, Fintype

def point {T : Type} [Field T] (x a c : T) : Chart w → T
  | .base => x
  | .left j => SigmaCargo.point x (a/x) c j
  | .right j => SigmaDuet.point x a c j

def factor {T : Type} [Field T] (x a c : T) : Chart w → T
  | .base => 1
  | .left j => SigmaCargo.factor x (a/x) c j
  | .right j => SigmaDuet.factor x a c j

#print axioms single
#print axioms paired
#print axioms point
#print axioms factor
end
end SigmaAccord
