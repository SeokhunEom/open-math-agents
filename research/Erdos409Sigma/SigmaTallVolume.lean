import SigmaTallPrice

/-! The relative logarithmic derivatives and their product commute with passage to the ultrafield. -/

namespace SigmaTall
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank (cross cubic slope disc nextVal vanish common simple invariant invariant_pos invariant_size
  cast_cubic cast_slope cast_cross cast_next ord_strict unit_of unit_nat fee_bound ld at_fixed next_diff
  ld_div ld_pow diff_cubic diff_disc profit ord_prod select_bound)
variable {w : ℕ}

section
variable {I T : Type} [Field T]

def volume [Fintype I] (x a : I → T) (c : I → Chart w) : T :=
  ∏ i, factor (x i) (a i) (c i)

def weights [Fintype I] (x a : I → ℕ) :=
  volume (w:=w) (fun i => (x i:ℚ)) (fun i => (a i:ℚ))
end

section
variable {K : Type} [Field K] [CharZero K] {x a : K}
variable (δ : Derivation ℚ K K)

lemma diff_point (ok : ∀ j : Chart w, point x a j≠0) (fixed : δ (a*x^2)=0) (j : Chart w) :
    ld δ (point x a j)=factor x a j*ld δ x := by
  have hx : x≠0 := ok .base
  have ha : a≠0 := ok .other
  cases j with
  | base => rw [point,factor,one_mul]
  | other => exact at_fixed δ hx ha fixed
  | next =>
    rw [point,factor,ld,next_diff δ hx ha fixed]
    ring
  | critical j k =>
    have n := ok (.critical j k)
    rw [point] at n
    have cn : cubic x≠0 := by
      intro h
      apply n
      rw [h,zero_pow (by omega),zero_div]
    have dn : disc (a*x^2)≠0 := by
      intro h
      apply n
      rw [h,zero_pow (by omega),div_zero]
    have z : ld δ (disc (a*x^2))=0 := by rw [ld,diff_disc δ fixed,zero_div]
    rw [point,factor,ld_div δ (pow_ne_zero _ dn) (pow_ne_zero _ cn),ld_pow δ cn,ld_pow δ dn,
      z,mul_zero,sub_zero,ld,diff_cubic,ld]
    field_simp
end

section
variable {K : Type} [Field K] {u : Ultrafilter ℕ} {φ : K →+* U u}
variable {x a : K} {s t : ℕ → ℚ}

lemma transport_point (ex : φ x=liftQ u s) (ea : φ a=liftQ u t) (j : Chart w) :
    φ (point x a j)=liftQ u (fun i => point (s i) (t i) j) := by
  cases j with
  | base => exact ex
  | other => exact ea
  | next =>
    change φ (nextVal x a)=liftQ u (nextVal s t)
    simp only [nextVal,map_add,map_mul,map_pow,map_one,ex,ea]
  | critical j k =>
    change φ (cubic x^(k.val+1)/disc (a*x^2)^(j.val+1))=
      liftQ u (cubic s^(k.val+1)/disc (t*s^2)^(j.val+1))
    simp only [map_div₀,cubic,disc,map_pow,map_mul,map_add,map_sub,map_ofNat,ex,ea,liftQ,mk_div]

lemma transport_factor (ex : φ x=liftQ u s) (ea : φ a=liftQ u t) (j : Chart w) :
    φ (factor x a j)=liftQ u (fun i => factor (s i) (t i) j) := by
  cases j with
  | base => change φ 1=liftQ u 1;simp
  | other => change φ (-2)=liftQ u (-2);simp only [map_neg,map_ofNat]
  | next =>
    change φ (cross x a/nextVal x a)=liftQ u (cross s t/nextVal s t)
    simp only [map_div₀,cross,nextVal,map_pow,map_mul,map_add,map_sub,map_one,map_ofNat,ex,ea,liftQ,mk_div]
  | critical j k =>
    change φ (((k.val+1:ℕ):K)*x*SigmaRank.slope x/cubic x)=
      liftQ u (((k.val+1:ℕ):ℕ → ℚ)*s*SigmaRank.slope s/cubic s)
    simp only [map_div₀,SigmaRank.slope,cubic,map_pow,map_mul,map_add,map_ofNat,map_natCast,ex,liftQ,mk_div]
end

section
variable {I K : Type} [Field K] {u : Ultrafilter ℕ} {φ : K →+* U u}
variable {x a : I → K} {s t : ℕ → I → ℕ}

lemma transport_volume [Fintype I] (ex : ∀ j, φ (x j)=Z u s j)
    (ea : ∀ j, φ (a j)=Z u t j) (c : I → Chart w) :
    φ (volume x a c)=liftQ u (fun i => weights (s i) (t i) c) := by
  have e : (fun i => weights (s i) (t i) c)=
      ∏ j, (fun i => factor (s i j:ℚ) (t i j:ℚ) (c j)) := by
    funext i
    rw [Finset.prod_apply]
    rfl
  rw [volume,map_prod,e,map_prod]
  apply Finset.prod_congr rfl
  intro j _
  exact transport_factor (ex j) (ea j) (c j)
end

#print axioms diff_point
#print axioms transport_point
#print axioms transport_volume
end
end SigmaTall
