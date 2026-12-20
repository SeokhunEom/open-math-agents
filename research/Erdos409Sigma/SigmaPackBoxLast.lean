import SigmaPackBoxLinear

/-! At the final differing coefficient, the two truncated sums determine the new entry. -/

namespace SigmaPackBox
noncomputable section
open Filter Finset
open scoped Classical
variable {m n r d B K : ℕ} {I : Type} [Fintype I]

lemma truncate (v : Fin d → ℚ) (a b : Fin d → ℕ) (j : Fin d)
    (p : ∀ i,j < i → a i=b i) (g : linear v a=linear v b) :
    (a j:ℚ)*v j-(b j:ℚ)*v j =
      linear (fun i => if i < j then v i else 0) b - linear (fun i => if i < j then v i else 0) a := by
  let w (i : Fin d) := if i < j then v i else 0
  have h : (linear v a-linear v b) + (linear w b-linear w a) =
      (a j:ℚ)*v j-(b j:ℚ)*v j := by
    unfold linear
    rw [←sum_sub_distrib,←sum_sub_distrib,←sum_add_distrib,sum_eq_single j]
    · simp [w]
    · intro i _ ne
      rcases lt_or_gt_of_ne ne with k|k
      · rw [show w i=v i from ite_eq_left k]
        ring
      rw [p i k]
      simp
    simp
  rwa [g,sub_self,zero_add,eq_comm] at h

#print axioms truncate
end
end SigmaPackBox
