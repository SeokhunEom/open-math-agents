import SigmaCargoDerivative

/-! All finite chart coordinates and determinants specialize entry by entry. -/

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
variable {I T : Type} [Field T]

def volume [Fintype I] (x a d : I → T) (c : I → Chart w) : T :=
  ∏ i, factor (x i) (a i) (d i) (c i)

def weights [Fintype I] (x a d : I → ℕ) :=
  volume (w:=w) (fun i => (x i:ℚ)) (fun i => (a i:ℚ)) (fun i => (d i:ℚ))
end


section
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
    simp only [out,map_sub,map_add,map_mul,map_pow,map_one,ex,ea,ed]
  | critical z j k =>
    cases z
    · change φ (cut false x d^(k.val+1)/disc d (d*(a*x^2))^(j.val+1))=
        liftQ u (cut false s f^(k.val+1)/disc f (f*(t*s^2))^(j.val+1))
      simp only [map_div₀,cut,disc,Bool.false_eq_true,ite_false,map_pow,
        map_mul,map_add,map_sub,map_one,map_ofNat,ex,ea,ed,liftQ,mk_div]
    · change φ (cut true x d^(k.val+1)/disc d (d*(a*x^2))^(j.val+1))=
        liftQ u (cut true s f^(k.val+1)/disc f (f*(t*s^2))^(j.val+1))
      simp only [map_div₀,cut,disc,ite_true,map_pow,
        map_mul,map_add,map_sub,map_one,map_ofNat,ex,ea,ed,liftQ,mk_div]

lemma transport_factor (ex : φ x=liftQ u s) (ea : φ a=liftQ u t)
    (ed : φ d=liftQ u f) (j : Chart w) :
    φ (factor x a d j)=liftQ u (fun i => factor (s i) (t i) (f i) j) := by
  cases j with
  | base => change φ 1=liftQ u 1;simp
  | other => change φ (-2)=liftQ u (-2);simp only [map_neg,map_ofNat]
  | next =>
    change φ (d*cross x a/out x a d)=liftQ u (f*cross s t/out s t f)
    simp only [map_div₀,cross,out,map_pow,map_mul,map_add,map_sub,map_one,map_ofNat,ex,ea,ed,liftQ,mk_div]
  | critical z j k =>
    cases z
    · change φ (((k.val+1:ℕ):K)*x*grad false x d/cut false x d)=
        liftQ u (((k.val+1:ℕ):ℕ → ℚ)*s*grad false s f/cut false s f)
      simp only [map_div₀,grad,cut,Bool.false_eq_true,ite_false,map_pow,
        map_mul,map_add,map_sub,map_one,map_ofNat,map_natCast,ex,ed,liftQ,mk_div]
    · change φ (((k.val+1:ℕ):K)*x*grad true x d/cut true x d)=
        liftQ u (((k.val+1:ℕ):ℕ → ℚ)*s*grad true s f/cut true s f)
      simp only [map_div₀,grad,cut,ite_true,map_pow,
        map_mul,map_add,map_one,map_ofNat,map_natCast,ex,liftQ,mk_div]
end

section
variable {I K : Type} [Field K] {u : Ultrafilter ℕ} {φ : K →+* U u}
variable {x a d : I → K} {s t f : ℕ → I → ℕ}

lemma transport_volume [Fintype I] (ex : ∀ j, φ (x j)=Z u s j)
    (ea : ∀ j, φ (a j)=Z u t j) (ed : ∀ j, φ (d j)=Z u f j) (c : I → Chart w) :
    φ (volume x a d c)=liftQ u (fun i => weights (s i) (t i) (f i) c) := by
  have e : (fun i => weights (s i) (t i) (f i) c)=
      ∏ j, (fun i => factor (s i j:ℚ) (t i j:ℚ) (f i j:ℚ) (c j)) := by
    funext i
    rw [Finset.prod_apply]
    rfl
  rw [volume,map_prod,e,map_prod]
  apply Finset.prod_congr rfl
  intro j _
  exact transport_factor (ex j) (ea j) (ed j) (c j)
end

#print axioms transport_point
#print axioms transport_factor
#print axioms transport_volume
end
end SigmaCargo
