import SigmaOffsetJump

/-! Closed and open balls at a common scale for the two-adic absolute value on rationals. -/

namespace SigmaOffset
noncomputable section
open Finset Polynomial SigmaAffineLift
open scoped Classical
variable {A B : ℚ[X]} {q r : ℤ} {w x y z M : ℚ}
variable {u v g h : Delta}

def Box (M x : ℚ) := padicNorm 2 x ≤ M
def Low (M x : ℚ) := padicNorm 2 x < M

lemma Box.add (a : Box M x) (b : Box M y) : Box M (x+y) :=
  padicNorm.nonarchimedean.trans (max_le a b)

lemma Low.add (a : Low M x) (b : Low M y) : Low M (x+y) :=
  lt_of_le_of_lt padicNorm.nonarchimedean (max_lt a b)

lemma Low.sub (a : Low M x) (b : Low M y) : Low M (x-y) :=
  lt_of_le_of_lt padicNorm.sub (max_lt a b)

lemma Box.times (a : Box M x) (n : ℕ) : Box M (n*x) := by
  unfold Box
  rw [padicNorm.mul]
  exact (mul_le_of_le_one_left (padicNorm.nonneg _) (padicNorm.of_nat n)).trans a

lemma Low.times (a : Low M x) (n : ℕ) : Low M (n*x) := by
  unfold Low
  rw [padicNorm.mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (padicNorm.nonneg _) (padicNorm.of_nat n)) a

lemma Box.shrink (a : Box M x) (p : 0 < M) (t : padicNorm 2 w < 1) : Low M (w*x) := by
  unfold Low
  rw [padicNorm.mul]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left a (padicNorm.nonneg _))
    (mul_lt_of_lt_one_left p t)

lemma Box.keep (a : Box M x) (t : padicNorm 2 w < 1) : Box M (w*x) := by
  unfold Box
  rw [padicNorm.mul]
  exact (mul_le_of_le_one_left (padicNorm.nonneg _) t.le).trans a

lemma Low.three (a : Low M (3*x)) : Low M x := by
  have h : padicNorm 2 (3:ℚ)=1 := by
    simpa using (padicNorm.int_eq_one_iff (p:=2) 3).mpr (by norm_num)
  unfold Low at a
  rwa [padicNorm.mul,h,one_mul] at a

#print axioms Box.add
#print axioms Low.add
#print axioms Low.sub
#print axioms Box.times
#print axioms Low.times
#print axioms Box.shrink
#print axioms Box.keep
#print axioms Low.three
end
end SigmaOffset
