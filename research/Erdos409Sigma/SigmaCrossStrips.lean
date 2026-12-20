import SigmaFourthGrowthEventual

/-! Partition the next prime into a fixed number of multiplicative intervals. -/

namespace SigmaCross
noncomputable section
open Filter Finset
open scoped Classical
open SigmaSieve (Next Chain)
open SigmaTall (limit limit_spec high high_spec high_le)
variable {e d m n N M i j a q r b B x z h : ℕ}
variable {A Q : ℕ → ℕ} {S T : Finset ℕ}

lemma select_ratio (v : 0 < e) (p : 2^(2*e) ≤ N) :
    ∃ B : ℕ, 2 ≤ B ∧ B^(2*e) ≤ N ∧ N ≤ B^(4*e) := by
  let B := Nat.nthRoot (2*e) N
  have b : 2 ≤ B := (Nat.le_nthRoot_iff (by omega)).mpr p
  refine ⟨B,b,(Nat.le_nthRoot_iff (by omega)).mp le_rfl,?_⟩
  rw [show 4*e=2*(2*e) by omega,pow_mul]
  exact (Nat.lt_pow_nthRoot_add_one (by omega : 2*e≠0) N).le.trans
    (Nat.pow_le_pow_left (show B+1 ≤ B^2 by nlinarith) _)

lemma cover_ratio (v : N≤B^(4*e)) (k : N<r) (j : r≤N^2) :
    ∃ i∈range (4*e),N*B^i<r ∧ r≤N*B^i*B := by
  have aux (m : ℕ) (h : r≤N*B^m) : ∃ i∈range m,N*B^i<r ∧ r≤N*B^i*B := by
    induction m with
    | zero => simp at h;omega
    | succ m ih =>
      by_cases t : r≤N*B^m
      · obtain ⟨i,u,f⟩ := ih t
        exact ⟨i,mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp u)),f⟩
      exact ⟨m,mem_range.mpr (by omega),by omega,by rwa [pow_succ,←mul_assoc] at h⟩
  exact aux _ (j.trans (by rw [sq];exact Nat.mul_le_mul_left _ v))

#print axioms select_ratio
#print axioms cover_ratio
end
end SigmaCross
