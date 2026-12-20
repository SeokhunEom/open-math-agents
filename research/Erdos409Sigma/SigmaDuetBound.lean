import SigmaDuetInvariants

/-! Both critical values are positive and cost at most twice the scaled input height. -/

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

lemma bound {c u : ℤ} (hc : 1≤ c) (hu : 256≤ u) (z : Bool) :
    0< disc z c u ∧ disc z c u ≤ 9*(c*u^2)^2 := by
  have p : 0< c := by omega
  have q : 0< u := by omega
  have f : 256≤ c*u := hu.trans (le_mul_of_one_le_left q.le hc)
  have g : c*u≤ c*u^2 := mul_le_mul_of_nonneg_left (by nlinarith) p.le
  have r : 1≤ c*u^2 := by omega
  cases z
  · simp only [disc,Bool.false_eq_true,ite_false]
    have h : c*u ≤ c*(u^2+u+1)-1 := by nlinarith only [r,hc]
    have t := pow_le_pow_left₀ (show 0≤ c*u by omega) h 2
    have k : c*(u^2+u+1)-1 ≤ 3*(c*u^2) := by
      have a : u^2+u+1 ≤ 3*u^2 := by nlinarith
      nlinarith only [mul_le_mul_of_nonneg_left a p.le]
    have s := pow_le_pow_left₀ (show 0≤ c*(u^2+u+1)-1 by omega) k 2
    constructor
    · nlinarith only [t,f]
    · nlinarith only [s,f]
  simp only [disc,ite_true]
  have l : 2 ≤ (u-1)^2 := by nlinarith
  have h : 2 ≤ c*(u-1)^2 := l.trans (le_mul_of_one_le_left (sq_nonneg _) hc)
  have b : c*(u-1)^2 ≤ c*u^2 := mul_le_mul_of_nonneg_left (by nlinarith) p.le
  constructor <;> nlinarith only [h,b,r]

#print axioms bound
end
end SigmaDuet
