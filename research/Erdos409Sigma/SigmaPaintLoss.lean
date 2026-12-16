import SigmaPaintHull

/-! A sufficiently large rectangular degree makes the exceptional proportion arbitrarily small. -/

namespace SigmaPaint
noncomputable section
open Matrix Module Finset MvPolynomial
open scoped Classical
variable {H I : Type} [Fintype H] {d c D : ℕ}

lemma loss (k d m c : ℕ) (h : k*m*d ≤ c) :
    k*((d+c+1)^m-(c+1)^m) ≤ (d+c+1)^m := by
  let A := c+1
  let B := d+c+1
  have a : A ≤ B := by unfold A B; omega
  have y : A+d = B := by unfold A B; omega
  have z (n : ℕ) : B*B^n ≤ B*A^n + n*d*B^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have t := Nat.mul_le_mul_right B ih
      have u := Nat.mul_le_mul_left (B*d) (Nat.pow_le_pow_left a n)
      calc
        B*B^(n+1) ≤ (B*A^n + n*d*B^n)*B := by rw [pow_succ,←mul_assoc]; exact t
        _ = B*A^(n+1) + n*d*B^(n+1) + B*d*A^n := by rw [pow_succ,pow_succ]; rw [← y]; ring
        _ ≤ B*A^(n+1) + n*d*B^(n+1) + B*d*B^n := Nat.add_le_add_left u _
        _ = _ := by ring
  have r : B*(B^m-A^m) ≤ m*d*B^m := by
    rw [Nat.mul_sub]
    exact Nat.sub_le_iff_le_add.mpr ((z m).trans (le_of_eq (add_comm _ _)))
  apply Nat.le_of_mul_le_mul_left _ (show 0 < B by unfold B; omega)
  rw [mul_left_comm]
  exact (Nat.mul_le_mul_left k r).trans (by
    rw [←mul_assoc,←mul_assoc]
    exact Nat.mul_le_mul_right _ (h.trans (by unfold B; omega)))

#print axioms loss
end
end SigmaPaint
