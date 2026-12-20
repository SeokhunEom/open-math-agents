import SigmaPackBoxRatio

/-! A difference of two bounded partial sums provides the denominator witness. -/

namespace SigmaPackBox
noncomputable section
open Filter Finset
open scoped Classical
variable {m n r d B K : ℕ} {I : Type} [Fintype I]

lemma difference {x : ℚ} {a b u v : ℕ}
    (p : a < b) (k : b < K) (i : u ≤ K^2*B) (j : v ≤ K^2*B)
    (h : (b:ℚ)*x-a*x=(u:ℚ)-v) :
    controlled B K x := by
  apply scaled (z:=(u:ℤ)-v) (Nat.sub_pos_of_lt p) ((Nat.sub_le b a).trans k.le)
  · omega
  rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast,Nat.cast_sub p.le,sub_mul]
  exact h

#print axioms difference
end
end SigmaPackBox
