import SigmaRecurrenceBox

/-! Interpolate a truncated binomial expansion by rational polynomials of controlled degree. -/

namespace SigmaRecurrence
noncomputable section
open Finset Polynomial Module
open scoped Classical NNReal
variable {d p m n k r : ℕ} {z : ℂ} {f g : ℚ[X]} {P : ℤ[X]}
variable {V : Type} [AddCommGroup V] [Module ℚ V] {T : Module.End ℚ V} {v : V}
variable {B : ℕ} {M : Module.End ℚ (Space d)} {x : Space d}

def expandAt (d : ℕ) (u : ℕ → ℚ) :=
  ∑ i ∈ range d, C (u i / (i.factorial:ℚ)) * descPochhammer ℚ i

lemma expand_degree (d : ℕ) (u : ℕ → ℚ) : (expandAt d u).natDegree ≤ d := by
  apply natDegree_sum_le_of_forall_le
  intro i h
  exact natDegree_mul_le.trans (by simpa using (mem_range.mp h).le)

lemma expand_eval (d : ℕ) (u : ℕ → ℚ) (n : ℕ) :
    (expandAt d u).eval (n:ℚ)=∑ i ∈ range d,u i * n.choose i := by
  rw [expandAt,eval_finsetSum]
  refine sum_congr rfl fun i _ => ?_
  rw [eval_mul,eval_C,descPochhammer_eval_eq_descFactorial,Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul,←mul_assoc,div_mul_cancel₀ _ (by positivity)]

lemma truncate (u : ℕ → ℚ) (h : ∀ i ≥ d,u i=0) (n : ℕ) :
    (expandAt d u).eval (n:ℚ)=∑ i ∈ range (n+1),u i*n.choose i := by
  rw [expand_eval]
  rcases le_total d (n+1) with a|a
  · exact sum_subset (range_mono a) fun i _ v => by
      rw [h i (le_of_not_gt (mt mem_range.mpr v)),zero_mul]
  exact (sum_subset (range_mono a) fun i _ v => by
    have t : n < i := le_of_not_gt (mt mem_range.mpr v)
    rw [Nat.choose_eq_zero_of_lt t,Nat.cast_zero,mul_zero]).symm

#print axioms expand_degree
#print axioms expand_eval
#print axioms truncate
end
end SigmaRecurrence
