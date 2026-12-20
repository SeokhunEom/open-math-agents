import SigmaTideMachine

/-! One nearby sign choice propagates to the next state while losing only three units of root-free radius. -/

namespace SigmaTide
noncomputable section
open Polynomial Finset
open scoped Classical
variable {P Q R A B F G : ℤ[X]} {z w : ℂ} {r s : ℝ} {t u : ℤ} {k j n m : ℕ}
variable {S T : ℤ[X]}

lemma Actual.plan (a : Actual t A Q R) (h : Safe (input A Q R) t r)
    (l : 2≤ r) (b : |(t:ℝ)-u|≤ r) : Plan u A Q R := by
  have j : 0< eval t A := lt_of_lt_of_le (by decide : (0:ℤ)<2) a.a
  have k : 0< eval t Q := lt_of_lt_of_le (by decide : (0:ℤ)<3) a.q
  refine ⟨⟨(h.dvd left).prime l a.ap,(h.dvd left).pos b j⟩,
    ⟨(h.dvd mid).prime l a.qp,(h.dvd mid).pos b k⟩,?_,a.aq,a.ar⟩
  exact a.rr.imp_right fun e => ⟨(h.dvd last).prime l e.1,
    (h.dvd last).pos b (lt_of_lt_of_le (by decide : (0:ℤ)<3) e.2)⟩

theorem Actual.read (a : Actual t A Q R) (h : Safe (input A Q R) t r)
    (l : 2≤ r) (b : |(t:ℝ)-u|≤ r) :
    step u (input A Q R)=output A Q R ∧ Safe (output A Q R) t (r-3) :=
  ⟨(a.plan h l b).step_eq,motion h a.a a.q (a.rr.imp_right fun e => e.2)⟩

#print axioms Actual.plan
#print axioms Actual.read
end
end SigmaTide
