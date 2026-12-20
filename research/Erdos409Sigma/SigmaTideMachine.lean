import SigmaTideSwap
import SigmaTideSign

/-! A polynomial and one integer fixing the signs determine the next polynomial whenever the input admits an oriented decomposition. -/

namespace SigmaTide
noncomputable section
open Polynomial Finset
open scoped Classical
variable {P Q R A B F G : ℤ[X]} {z w : ℂ} {r s : ℝ} {t u : ℤ} {k j n m : ℕ}
variable {S T : ℤ[X]}

def transition (u : ℤ) (F G : ℤ[X]) :=
  ∃ A Q R,Plan u A Q R ∧ input A Q R=F ∧ output A Q R=G

def step (u : ℤ) (F : ℤ[X]) : ℤ[X] :=
  if h : ∃ G,transition u F G then h.choose else 0

lemma Plan.step_eq (h : Plan u A Q R) :
    step u (input A Q R)=output A Q R := by
  have e : ∃ G,transition u (input A Q R) G := ⟨_,A,Q,R,h,rfl,rfl⟩
  rw [step,dite_eq_left e]
  obtain ⟨B,S,T,g,w,k⟩ := e.choose_spec
  exact k.symm.trans (g.deterministic h w)

structure Actual (t : ℤ) (A Q R : ℤ[X]) : Prop where
  ap : Prime (eval t A)
  qp : Prime (eval t Q)
  a : 2≤ eval t A
  q : 3≤ eval t Q
  rr : R=1 ∨ (Prime (eval t R) ∧ 3≤ eval t R)
  aq : A≠Q
  ar : A≠R

#print axioms transition
#print axioms step
#print axioms Plan.step_eq
#print axioms Actual
end
end SigmaTide
