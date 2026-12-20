import SigmaTideRadius

/-! At a complex argument of modulus at least three, every positive-length geometric sum has modulus at least two. -/

namespace SigmaTide
noncomputable section
open Polynomial Finset
open scoped Classical
variable {P Q R A B F G : ℤ[X]} {z w : ℂ} {r s : ℝ} {t u : ℤ} {k j n m : ℕ}

def geom (Q : ℤ[X]) : ℕ → ℤ[X]
  | 0 => 1
  | k+1 => Q*geom Q k + 1

lemma unit_add (v : 3≤‖w‖) (a : 1≤‖z‖) : 2≤‖w*z+1‖ := by
  have e := norm_sub_norm_le (w*z) (-1)
  rw [sub_neg_eq_add,norm_neg,norm_one,norm_mul] at e
  linarith only [e,mul_le_mul v a zero_le_one (norm_nonneg w)]

lemma geom_bound (h : 3≤‖value w Q‖) (e : 0< k) : 2≤‖value w (geom Q k)‖ := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [geom,map_add,map_mul,map_one]
    apply unit_add h
    by_cases b : k=0
    · simp [b,geom]
    exact (by norm_num : (1:ℝ)≤2).trans (ih (by omega))

def part (Q R : ℤ[X]) :=
  if R=1 then geom Q 2 else if Q=R then geom Q 4 else geom Q 2*geom R 2

def input (A Q R : ℤ[X]) := A*(Q*R)^2
def output (A Q R : ℤ[X]) := (A+1)*part Q R-1

lemma part_bound (v : 3≤‖value w Q‖) (t : R=1 ∨ 3≤‖value w R‖) :
    2≤‖value w (part Q R)‖ := by
  unfold part
  split
  · exact geom_bound v (by decide)
  next e =>
    split
    · exact geom_bound v (by decide)
    rw [map_mul,norm_mul]
    exact (geom_bound v (by decide : 0<2)).trans (le_mul_of_one_le_right (norm_nonneg _)
      ((by norm_num : (1:ℝ)≤2).trans (geom_bound (t.resolve_left e) (by decide))))

#print axioms geom
#print axioms unit_add
#print axioms geom_bound
#print axioms part
#print axioms input
#print axioms output
#print axioms part_bound
end
end SigmaTide
