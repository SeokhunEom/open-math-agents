import SigmaPadScale
import SigmaPadLeft

/-! Damping costs at most a controlled power in the row norm. -/

namespace SigmaPad
noncomputable section
open Filter Finset SigmaProbes
open scoped Classical
variable {p m n j k : ℕ} [Fact p.Prime] {c d B : ℚ} {I : Type} [Fintype I]
variable {x y z : ℕ → ℚ} {e f g a b q r o : I → ℚ} {J : ℕ → I → ℚ}
open SigmaPeak
variable {V : (I → ℚ) → Prop} {w : I → ℚ} {s : Finset I}

variable {P : I → Fin (m+1) → ℚ}

open SigmaCoarse (one_le positive power)
def cost (m k : ℕ) := k + (k+k)*m

lemma Left.control (h : Left p P J) (b : ∀ i,Box p (P i) ((p:ℚ)^k)) (u : 0≤ c)
    (t : ∀ n≤ m,padicNorm p (coeff J e n)≤ c) :
    Box p e ((p:ℚ)^k*c) := by
  by_cases a : e=0
  · intro i
    rw [a,Pi.zero_apply,padicNorm.zero]
    exact mul_nonneg (positive _ _).le u
  obtain ⟨i,s,_,v⟩ := major p a
  exact fun j => (v j).trans ((h.big e i s v).trans
    (box_form (b i) (fun n => t n (Nat.le_of_lt_succ n.isLt)) (positive _ _).le u))

theorem Left.short (h : Left p P J) (b : ∀ i,Box p (P i) ((p:ℚ)^k)) (u : 0≤ c)
    (t : ∀ n≤ m,padicNorm p (coeff (weight ((p:ℚ)^(k+k)) J) e n)≤ c) :
    Box p e ((p:ℚ)^(cost m k)*c) := by
  rw [cost,pow_add,mul_assoc]
  apply h.control b (mul_nonneg (positive p _).le u)
  intro n v
  have a := t n v
  have f : coeff (weight ((p:ℚ)^(k+k)) J) e n=(p:ℚ)^((k+k)*n)*coeff J e n := by
    rw [pow_mul]
    simp only [coeff,weight,form,Pi.smul_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [f,padicNorm.mul,power,inv_mul_le_iff₀ (positive p _)] at a
  exact a.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le p)
    (Nat.mul_le_mul_left _ v)) u)

#print axioms Left.control
#print axioms Left.short
end
end SigmaPad
