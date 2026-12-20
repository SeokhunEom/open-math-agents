import SigmaTideRead

/-! The polynomial transition never increases degree when the input is nonzero. -/

namespace SigmaTide
noncomputable section
open Polynomial Finset
open scoped Classical
variable {P Q R A B F G : ℤ[X]} {z w : ℂ} {r s : ℝ} {t u : ℤ} {k j n m : ℕ}
variable {S T : ℤ[X]}

lemma geom_degree (Q : ℤ[X]) (k : ℕ) : (geom Q k).natDegree≤ k*Q.natDegree := by
  induction k with
  | zero => simp [geom]
  | succ k ih =>
    rw [geom,Nat.succ_mul]
    have w := natDegree_mul_le (p:=Q) (q:=geom Q k)
    apply (natDegree_add_le ..).trans
    rw [natDegree_one]
    omega

lemma part_degree (Q R : ℤ[X]) :
    (part Q R).natDegree≤2*(Q.natDegree+R.natDegree) := by
  unfold part
  split
  · exact (geom_degree Q 2).trans (by omega)
  split
  next h => rw [h]; exact (geom_degree R 4).trans (by omega)
  apply (natDegree_mul_le ..).trans
  have h := geom_degree Q 2
  have k := geom_degree R 2
  omega

theorem degree (n : input A Q R≠0) :
    (output A Q R).natDegree≤(input A Q R).natDegree := by
  have p : A≠0 := left_ne_zero_of_mul n
  have q : (Q*R)^2≠0 := right_ne_zero_of_mul n
  have t : Q*R≠0 := fun e => q (by rw [e];simp)
  rw [output,input,natDegree_mul p q,natDegree_pow,natDegree_mul (left_ne_zero_of_mul t)
    (right_ne_zero_of_mul t)]
  apply (natDegree_sub_le ..).trans
  rw [natDegree_one,max_eq_left (Nat.zero_le _)]
  apply (natDegree_mul_le ..).trans
  have a := natDegree_add_le A 1
  rw [natDegree_one] at a
  have g := part_degree Q R
  omega

#print axioms geom_degree
#print axioms part_degree
#print axioms degree
end
end SigmaTide
