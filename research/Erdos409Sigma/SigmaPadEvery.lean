import SigmaPadEliminate

/-! Extend the uniform precision estimate to unnormalized rows. -/

namespace SigmaPad
noncomputable section
open Filter Finset SigmaProbes
open scoped Classical
variable {p m n j k : ℕ} [Fact p.Prime] {c d B : ℚ} {I : Type} [Fintype I]
variable {x y z : ℕ → ℚ} {e f g a b q r o : I → ℚ} {J : ℕ → I → ℚ}
open SigmaPeak
variable {V : (I → ℚ) → Prop} {w : I → ℚ} {s : Finset I}


theorem full (h : Space V) (r : 0< B) (m : ∀ t i,padicNorm p (form (pick p V t i) w)< B⁻¹)
    (b : V e) (s : 0< c) (u : Box p e (B*c)) :
    padicNorm p (form e w)< c := by
  by_cases t : e=0
  · simpa only [t,form,Pi.zero_apply,zero_mul,sum_const_zero,padicNorm.zero] using s
  obtain ⟨j,v,x,_⟩ := major p t
  have g := check_all (s:=univ) h (inv_pos.mpr r) m _ (h.scale _ b) x
    (by intro i a; exact (a (mem_univ i)).elim)
  have y : e=e j • ((e j)⁻¹ • e) := by
    rw [smul_smul,mul_inv_cancel₀ v,one_smul]
  conv_lhs => rw [y,smul,padicNorm.mul]
  apply (mul_le_mul_of_nonneg_right (u j) (padicNorm.nonneg _)).trans_lt
  have a := mul_lt_mul_of_pos_left g (mul_pos r s)
  rwa [mul_right_comm B c B⁻¹,mul_inv_cancel₀ r.ne',one_mul] at a

#print axioms full
end
end SigmaPad
