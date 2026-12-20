import SigmaDuetDirection

/-! The exceptional tests commute with evaluation in a sample field. -/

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
variable {K : Type} [Field K] {u : Ultrafilter ℕ} {φ : K →+* U u}
variable {x a d : K} {s t f : ℕ → ℚ}

lemma transport_point (ex : φ x=liftQ u s) (ea : φ a=liftQ u t)
    (ed : φ d=liftQ u f) (j : Chart w) :
    φ (point x a d j)=liftQ u (fun i => point (s i) (t i) (f i) j) := by
  cases j with
  | base => exact ex
  | other => exact ea
  | next =>
    change φ (out x a d)=liftQ u (out s t f)
    simp only [out,G,map_sub,map_add,map_mul,map_pow,map_one,ex,ea,ed]
  | critical z j k =>
    cases z
    · change φ (cut false x a^(k.val+1)/disc false d (x*a)^(j.val+1))=
      liftQ u (cut false s t^(k.val+1)/disc false f (s*t)^(j.val+1))
      simp only [map_div₀,cut,disc,hinge,Bool.false_eq_true,ite_false,map_pow,
        map_mul,map_add,map_sub,map_one,map_ofNat,ex,ea,ed,liftQ,mk_div]
    · change φ (cut true x a^(k.val+1)/disc true d (x*a)^(j.val+1))=
      liftQ u (cut true s t^(k.val+1)/disc true f (s*t)^(j.val+1))
      simp only [map_div₀,cut,disc,hinge,ite_true,map_pow,
        map_mul,map_add,map_sub,map_one,map_ofNat,ex,ea,ed,liftQ,mk_div]

lemma transport_factor (ex : φ x=liftQ u s) (ea : φ a=liftQ u t)
    (ed : φ d=liftQ u f) (j : Chart w) :
    φ (factor x a d j)=liftQ u (fun i => factor (s i) (t i) (f i) j) := by
  cases j with
  | base => change φ 1=liftQ u 1;simp
  | other => change φ (-1)=liftQ u (-1);simp only [map_neg,map_one]
  | next =>
    change φ (-charge x a d/out x a d)=liftQ u (-charge s t f/out s t f)
    simp only [map_div₀,charge,out,hinge,G,map_neg,map_pow,map_mul,map_add,map_sub,
      map_one,map_ofNat,ex,ea,ed,liftQ,mk_div]
  | critical z j k =>
    cases z
    · change φ (-((k.val+1:ℕ):K)*grad false x a/cut false x a)=
        liftQ u (-((k.val+1:ℕ):ℕ → ℚ)*grad false s t/cut false s t)
      simp only [map_div₀,grad,cut,hinge,Bool.false_eq_true,ite_false,
        map_mul,map_add,map_sub,map_natCast,map_neg,ex,ea,liftQ,mk_div]
    · change φ (-((k.val+1:ℕ):K)*grad true x a/cut true x a)=
        liftQ u (-((k.val+1:ℕ):ℕ → ℚ)*grad true s t/cut true s t)
      simp only [map_div₀,grad,cut,hinge,ite_true,
        map_mul,map_add,map_sub,map_one,map_ofNat,map_natCast,map_neg,ex,ea,liftQ,mk_div]

#print axioms transport_point
#print axioms transport_factor
end
end SigmaDuet
