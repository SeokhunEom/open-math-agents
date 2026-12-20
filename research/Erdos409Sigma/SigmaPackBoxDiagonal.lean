import SigmaPackBoxDifference
import SigmaPackBoxLast

/-! An equality between two different sums controls the entry at the last differing coefficient. -/

namespace SigmaPackBox
noncomputable section
open Filter Finset
open scoped Classical
variable {m n r d B K : ℕ} {I : Type} [Fintype I]

lemma diagonal {a b : Fin d → ℕ} {j : Fin d} {v : Fin d → ℚ}
    (k : d ≤ K) (p : ∀ i, a i < K) (g : ∀ i,b i < K)
    (h : ∀ i,i < j → small B (v i)) (e : ∀ i,j < i → a i=b i)
    (q : a j ≠ b j) (u : linear v a=linear v b) : controlled B K (v j) := by
  have m (i : Fin d) : small B (if i < j then v i else 0) := by
    split
    · exact h i (by assumption)
    exact ⟨0,Nat.zero_le _,by simp⟩
  choose w f t using m
  have r := truncate v a b j e u
  rw [funext t,linear_nat,linear_nat] at r
  have z (c : Fin d → ℕ) (s : ∀ i,c i < K) : total w c ≤ K^2*B := by
    rw [sq]
    exact (bound f s).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ k))
  rcases q.lt_or_gt with i|i
  · exact difference i (g j) (z a p) (z b g) (by rw [←neg_sub, r,neg_sub])
  exact difference i (p j) (z b g) (z a p) r

#print axioms diagonal
end
end SigmaPackBox
