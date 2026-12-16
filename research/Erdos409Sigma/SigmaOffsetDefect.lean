import SigmaAffineFinite

/-! Measure deviations from the exact formal solution P(T) = -T. A coefficient identity is valid without height bounds. -/

namespace SigmaOffset
noncomputable section
open Finset Polynomial SigmaAffineLift
open scoped Classical
variable {A B : ℚ[X]} {q r : ℤ} {w x y z M : ℚ}

structure Delta where
  a : ℚ
  b : ℚ
  c : ℚ
  d : ℚ

def delta (P : ℚ[X]) : Delta := ⟨P.coeff 0,P.coeff 1+1,P.coeff 2,P.coeff 3⟩

def Delta.val (u : Delta) (t : ℚ) := u.a + (u.b-1)*t + u.c*t^2 + u.d*t^3

lemma delta_eval (p : A.natDegree ≤ 3) (t : ℚ) : (delta A).val t=A.eval t := by
  rw [eval_eq_sum_range' (by omega : A.natDegree < 4)]
  simp [Delta.val,delta,sum_range_succ]

lemma six {a b c d e f : ℚ} (p : ∀ i : ℚ,a+b*i+c*i^2+d*i^3+e*i^4+f*i^5=0) :
    a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ e=0 ∧ f=0 := by
  have h := p 0
  have i := p 1
  have j := p (-1)
  have k := p 2
  have l := p (-2)
  have m := p 3
  clear p
  norm_num at *
  constructor
  · exact h
  all_goals repeat' first | constructor | linarith

#print axioms delta_eval
#print axioms six
end
end SigmaOffset
