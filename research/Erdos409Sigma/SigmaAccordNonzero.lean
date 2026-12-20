import SigmaAccordQuotient

/-! All test functions and derivative factors are nonzero on every branch. -/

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

namespace Row
variable (h : Row w N x a c y b)
include h

lemma cut_ne (z : Bool) : SigmaCargo.cut z (x:ℚ) c≠0 ∧ SigmaCargo.grad z (x:ℚ) c≠0 := by
  obtain ⟨f,g,_⟩ := SigmaCargo.cut_bound h.xbig.le h.cp h.ap z
  have p : (0:ℚ)< SigmaCargo.cut z (x:ℚ) c := by
    cases z <;> simp only [SigmaCargo.cut,ite_true,Bool.false_eq_true,ite_false] at f ⊢ <;> exact_mod_cast f
  have q : (0:ℚ)< SigmaCargo.grad z (x:ℚ) c := by
    cases z <;> simp only [SigmaCargo.grad,ite_true,Bool.false_eq_true,ite_false] at g ⊢ <;> exact_mod_cast g
  exact ⟨p.ne',q.ne'⟩

lemma next_ne : SigmaCargo.out (x:ℚ) ((a:ℚ)/x) c≠0 := by
  have v : (1:ℚ)< c*((a:ℚ)/x+1) := one_lt_mul_of_le_of_lt
    (by exact_mod_cast (show 1≤ c from h.cp)) (by linarith [h.quotient])
  have e : (1:ℚ)≤ (x:ℚ)^2+x+1 := by nlinarith [Nat.cast_nonneg (α:=ℚ) x]
  exact (sub_pos.mpr (one_lt_mul_of_lt_of_le v e)).ne'

lemma point_ne (j : Chart w) : point (x:ℚ) a c j≠0 := by
  have p : (x:ℚ)≠0 := by exact_mod_cast h.xp.ne'
  cases j with
  | base => exact p
  | right j => exact SigmaDuet.point_ne h.xbig h.xa h.cp j
  | left j =>
    cases j with
    | base => exact p
    | other => exact (zero_lt_one.trans h.quotient).ne'
    | next => exact h.next_ne
    | critical z i j =>
      exact div_ne_zero (pow_ne_zero _ (h.cut_ne z).1) (pow_ne_zero _ h.disc_pos.ne')

lemma factor_ne (j : Chart w) : factor (x:ℚ) a c j≠0 := by
  have p : (x:ℚ)≠0 := by exact_mod_cast h.xp.ne'
  have g : (c:ℚ)≠0 := by exact_mod_cast h.cp.ne'
  cases j with
  | base => exact one_ne_zero
  | right j => exact SigmaDuet.factor_ne h.xbig h.xa h.cp j
  | left j =>
    cases j with
    | base | other => norm_num [factor,SigmaCargo.factor]
    | next => exact div_ne_zero (mul_ne_zero g h.nz) h.next_ne
    | critical z i j =>
      rw [factor,SigmaCargo.factor]
      exact div_ne_zero (mul_ne_zero (mul_ne_zero (by positivity) p) (h.cut_ne z).2) (h.cut_ne z).1
end Row

#print axioms Row.point_ne
#print axioms Row.factor_ne
end
end SigmaAccord
