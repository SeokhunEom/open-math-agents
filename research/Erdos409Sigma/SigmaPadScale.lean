import SigmaPadEvery

/-! Integral geometric damping preserves accuracy for cubic equations. -/

namespace SigmaPad
noncomputable section
open Filter Finset SigmaProbes
open scoped Classical
variable {p m n j k : ℕ} [Fact p.Prime] {c d B : ℚ} {I : Type} [Fintype I]
variable {x y z : ℕ → ℚ} {e f g a b q r o : I → ℚ} {J : ℕ → I → ℚ}
open SigmaPeak
variable {V : (I → ℚ) → Prop} {w : I → ℚ} {s : Finset I}


def weight (s : ℚ) (J : ℕ → I → ℚ) (n : ℕ) : I → ℚ := s^n • J n

omit [Fintype I] in
lemma weight_zero (s : ℚ) (J : ℕ → I → ℚ) : weight s J 0=J 0 :=
  by rw [weight,pow_zero,one_smul]

lemma weighted (s : ℚ) (x y : ℕ → ℚ) (n : ℕ) :
    conv (fun t => s^t*x t) (fun t => s^t*y t) n = s^n * conv x y n := by
  rw [conv,conv,mul_sum]
  apply sum_congr rfl
  intro i h
  rw [mul_mul_mul_comm,←pow_add,HasAntidiagonal.mem_antidiagonal.mp h]

omit [Fintype I] in
theorem weight_cube (s : ℚ) (J : ℕ → I → ℚ) (n : ℕ) :
    cube (weight s J) n = s^n • cube J n := by
  funext j
  simp only [cube,weight,Pi.smul_apply,smul_eq_mul]
  rw [funext (weighted s (fun t => J t j.1) (fun t => J t j.2.1))]
  exact weighted s (conv (fun t => J t j.1) (fun t => J t j.2.1)) (fun t => J t j.2.2) n

theorem accurate_weight {E : Cube I → ℚ} (h : Accurate p m J B E)
    (t : padicNorm p c ≤ 1) : Accurate p m (weight c J) B E := by
  intro d g v n s
  rw [weight_cube]
  have e : form E (c^n • cube J n)=c^n*form E (cube J n) := by
    simp only [form,Pi.smul_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun i _ => mul_left_comm _ _ _
  rw [e,padicNorm.mul,SigmaCoarse.norm_pow]
  exact (mul_le_of_le_one_left (padicNorm.nonneg _) (pow_le_one₀ (padicNorm.nonneg _) t)).trans_lt
    (h d g v n s)

#print axioms weight_zero
#print axioms weighted
#print axioms weight_cube
#print axioms accurate_weight
end
end SigmaPad
