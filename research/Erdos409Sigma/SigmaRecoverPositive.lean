import SigmaRecoverFormula

/-! The obstruction never vanishes at a rational state of size at least one. -/

namespace SigmaRecover
noncomputable section
open scoped Classical
variable {h w r x y t v : ℚ}

lemma force_zero (p : 1≤h) (a : obstruction h x y=0) : x=0 ∧ y=0 := by
  have z : (x^2-x*y+y^2)*y^2 ≥ 0 :=
    mul_nonneg (by nlinarith [sq_nonneg (x-y)]) (sq_nonneg _)
  have b : (2*x^2-x*y)^2+(x*y-2*y^2)^2+2*(x*y)^2 ≤ 0 := by
    unfold obstruction at a
    nlinarith only [a,mul_nonneg (sub_nonneg.mpr p) z]
  have c : x*y=0 := by
    nlinarith only [b,sq_nonneg (2*x^2-x*y),sq_nonneg (x*y-2*y^2),sq_nonneg (x*y)]
  rw [c] at b
  have d : x^2=0 ∧ y^2=0 := by
    constructor <;> nlinarith [sq_nonneg (x^2),sq_nonneg (y^2)]
  exact ⟨sq_eq_zero_iff.mp d.1,sq_eq_zero_iff.mp d.2⟩

lemma impossible (p : 1≤h) (g : t+2*v=h+1)
    (a : lhs h t v=0) (b : rhs h t v=0) : False := by
  unfold lhs at a
  unfold rhs at b
  have s : v*(v-(h+1)*t)=0 := by linear_combination b-a
  rcases mul_eq_zero.mp s with j|j
  · rw [j] at a g
    nlinarith
  rw [sub_eq_zero.mp j] at a g
  have k : (3*h+2)*h*t^2=0 := by linear_combination a
  have z : t=0 := by
    by_contra z
    have : (3*h+2)*h*t^2>0 := by
      have : h>0 := by linarith
      positivity
    linarith
  rw [z] at g
  linarith

theorem check_ne (p : 1≤h) (w : ℚ) : check h w≠0 := by
  intro j
  obtain ⟨a,b⟩ := force_zero p j
  exact impossible p (by ring) a b

#print axioms force_zero
#print axioms impossible
#print axioms check_ne
end
end SigmaRecover
