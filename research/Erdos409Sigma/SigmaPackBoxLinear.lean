import SigmaPackBoxCount

/-! Read a rational functional on the rows and transfer collisions to the rational sums. -/

namespace SigmaPackBox
noncomputable section
open Filter Finset
open scoped Classical
variable {m n r d B K : ℕ} {I : Type} [Fintype I]

def linear (v : Fin d → ℚ) (a : Fin d → ℕ) := ∑ i,(a i:ℚ)*v i

lemma linear_nat {a v : Fin d → ℕ} :
    linear (fun i => (v i:ℚ)) a=total v a := by
  simp [linear,total]

lemma linear_transfer {a b : Fin d → ℕ} {v w : Fin d → ℚ} {c : ℚ}
    (h : linear v a=linear v b) (g : linear w a=linear w b) :
    linear (fun i => v i+w i) a=linear (fun i => v i+w i) b ∧
      linear (fun i => c*v i) a=linear (fun i => c*v i) b := by
  have l (x : Fin d → ℕ) : linear (fun i => v i+w i) x = linear v x+linear w x := by
    simp [linear,mul_add,sum_add_distrib]
  have m (x : Fin d → ℕ) : linear (fun i => c*v i) x = c*linear v x := by
    simp only [linear,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [l,l,m,m,h,g]
  exact ⟨rfl,rfl⟩

#print axioms linear_nat
#print axioms linear_transfer
end
end SigmaPackBox
