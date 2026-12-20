import SigmaCargoOrders

/-! A row may also be a freely adjoined prime. The complementary factor supplies a unit at that prime. -/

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

structure Row (w N x a c y b : ℕ) : Prop where
  px : x.Prime
  xbig : 256< x
  ap : 0< a
  cp : 0< c
  xc : x.Coprime a
  active : y=1 ∨ Cell w N x a c y b

lemma Cell.row (h : Cell w N x a c y b) : Row w N x a c y b :=
  ⟨h.px,h.xbig,h.ap,h.cp,h.xc,.inr h⟩

inductive Chart (w : ℕ) where
  | base
  | other
  | next
  | critical (z : Bool) (j k : Fin (3*(2*w)+1))
deriving DecidableEq, Fintype

def point {T : Type} [Field T] (x a c : T) : Chart w → T
  | .base => x
  | .other => a
  | .next => out x a c
  | .critical z j k => cut z x c^(k.val+1)/disc c (c*(a*x^2))^(j.val+1)

def factor {T : Type} [Field T] (x a c : T) : Chart w → T
  | .base => 1
  | .other => -2
  | .next => c*cross x a/out x a c
  | .critical z _ k => ((k.val+1:ℕ):T)*x*grad z x c/cut z x c

namespace Row
variable (h0 : Row w N x a c y b)
include h0

lemma xp : 0< x := h0.px.pos

lemma yp : 0< y := h0.active.elim (fun z => by omega) Cell.yp

lemma nx : ¬x∣(cross (x:ℤ) (a:ℤ)).natAbs := by
  intro hx
  have g : (x:ℤ)∣cross (x:ℤ) (a:ℤ) := Int.natAbs_dvd_natAbs.mp hx
  obtain ⟨t,e⟩ := g
  have z : x∣2*a := by
    apply Int.natCast_dvd_natCast.mp
    refine ⟨2*x+1-a-t,?_⟩
    unfold cross at e
    push_cast
    linear_combination -e
  have p := h0.xc.dvd_of_dvd_mul_right z
  have u := Nat.le_of_dvd (by decide : 0<2) p
  have := h0.xbig
  omega

lemma nz : cross (x:ℤ) (a:ℤ)≠0 := by
  intro e
  apply h0.nx
  rw [e]
  exact dvd_zero _


lemma point_ne (j : Chart w) : point (x:ℚ) (a:ℚ) c j≠0 := by
  have xp := h0.xp
  have ap := h0.ap
  have cp := h0.cp
  cases j with
  | base | other => simp only [point]; positivity
  | next =>
    rw [point,out]
    have u : (1:ℚ)≤ c := by exact_mod_cast cp
    have z : (0:ℚ)< a := by exact_mod_cast ap
    have d : (1:ℚ)< c*(a+1) := by nlinarith
    have t : (0:ℚ)< x := by exact_mod_cast xp
    have e : (1:ℚ)≤(x:ℚ)^2+x+1 := by nlinarith
    exact (sub_pos.mpr (one_lt_mul_of_lt_of_le d e)).ne'
  | critical z i j =>
    rw [point]
    have h := (cut_bound h0.xbig.le cp ap z).1
    have p : (0:ℚ)< cut z (x:ℚ) (c:ℚ) := by
      cases z <;> simp only [cut,ite_true,Bool.false_eq_true,ite_false] at h ⊢ <;> exact_mod_cast h
    have lo : 256≤ c*(a*x^2) := h0.xbig.le.trans ((Nat.le_self_pow (by decide : 2≠0) x).trans
      ((Nat.le_mul_of_pos_left _ ap).trans (Nat.le_mul_of_pos_left _ cp)))
    have le : c≤ c*(a*x^2) := Nat.le_mul_of_pos_right _ (mul_pos ap (pow_pos xp 2))
    have v := (bound (Int.natCast_nonneg c) (by exact_mod_cast le : (c:ℤ)≤↑(c*(a*x^2)))
      (by exact_mod_cast lo)).1
    have q : (0:ℚ)< disc (c:ℚ) (c*(a*x^2)) := by
      unfold disc at v ⊢
      push_cast at v
      exact_mod_cast v
    exact div_ne_zero (pow_ne_zero _ p.ne') (pow_ne_zero _ q.ne')

lemma factor_ne (j : Chart w) : factor (x:ℚ) (a:ℚ) c j≠0 := by
  have xp := h0.xp
  have ap := h0.ap
  have cp := h0.cp
  cases j with
  | base | other => norm_num [factor]
  | next =>
    rw [factor,cast_cross]
    exact div_ne_zero (mul_ne_zero (by positivity) (Int.cast_ne_zero.mpr h0.nz)) (h0.point_ne .next)
  | critical z i j =>
    rw [factor]
    obtain ⟨h,t,_⟩ := cut_bound h0.xbig.le cp ap z
    have p : (0:ℚ)< cut z (x:ℚ) (c:ℚ) := by
      cases z <;> simp only [cut,ite_true,Bool.false_eq_true,ite_false] at h ⊢ <;> exact_mod_cast h
    have q : (0:ℚ)< grad z (x:ℚ) (c:ℚ) := by
      cases z <;> simp only [grad,ite_true,Bool.false_eq_true,ite_false] at t ⊢ <;> exact_mod_cast t
    positivity
end Row

#print axioms Cell.row
#print axioms Row.point_ne
#print axioms Row.factor_ne
end
end SigmaCargo
