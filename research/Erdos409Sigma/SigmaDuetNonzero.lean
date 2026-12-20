import SigmaDuetCharts

/-! Nonvanishing of every chart holds throughout the ordered chamber. -/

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

lemma out_pos (p : 0< x) (v : 0< c) (a : ℕ) :
    0< out (x:ℚ) (a:ℚ) c := by
  have t : 1< G (x:ℚ) := by
    unfold G
    have : (0:ℚ)< x := by exact_mod_cast p
    nlinarith
  have u : 1≤ G (a:ℚ) := by unfold G; nlinarith [Nat.cast_nonneg (α:=ℚ) a]
  exact sub_pos.mpr (one_lt_mul_of_lt_of_le (one_lt_mul_of_le_of_lt
    (by exact_mod_cast (show 1≤ c from v)) t) u)

lemma point_ne (p : 256< x) (h : x< a) (v : 0< c) (j : Chart w) :
    point (x:ℚ) a c j≠0 := by
  have m : 0< x := by omega
  have u : 0< a := m.trans h
  have y : 256≤ x*a := p.le.trans (Nat.le_mul_of_pos_right _ u)
  cases j with
  | base | other => simp only [point];positivity
  | next => exact (out_pos m v _).ne'
  | critical z j k =>
    rw [point,cast_cut m h,cast_disc v y]
    have f := (measures m h z).2.2.1
    have t := (invariant v y z).2.1
    positivity

lemma factor_ne (p : 256< x) (h : x< a) (v : 0< c) (j : Chart w) :
    factor (x:ℚ) a c j≠0 := by
  have m : 0< x := by omega
  cases j with
  | base | other => norm_num [factor]
  | next =>
    rw [factor,cast_charge]
    exact div_ne_zero (neg_ne_zero.mpr (Int.cast_ne_zero.mpr (price_pos h v).ne')) (out_pos m v _).ne'
  | critical z j k =>
    rw [factor,cast_cut m h,cast_grad m h]
    obtain ⟨_,_,f,g,_⟩ := measures m h z
    exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr (by positivity)) (by positivity)) (by positivity)

#print axioms out_pos
#print axioms point_ne
#print axioms factor_ne
end
end SigmaDuet
