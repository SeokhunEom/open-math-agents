import SigmaContactSlope

/-! Distance from the unit circle is controlled by either geometric factor. -/

namespace SigmaSpin
noncomputable section
open SigmaContact
open scoped Classical
variable {A Q R s z : ℂ} {B C M H : ℝ}

def gap (z : ℂ) := |‖z‖-1|

lemma gap_one (z : ℂ) : gap z ≤ ‖z+1‖ := by
  simpa [gap,sub_neg_eq_add] using abs_norm_sub_norm_le z (-1)

lemma gap_two (z : ℂ) : gap z ≤ ‖G z‖ := by
  have t := abs_norm_sub_norm_le (z^3) (1:ℂ)
  rw [norm_one,norm_pow,show z^3-1 = (z-1)*G z by unfold G;ring,norm_mul,
    show ‖z‖^3-1=(‖z‖-1)*(‖z‖^2+‖z‖+1) by ring,abs_mul,abs_of_pos
      (by positivity : 0<‖z‖^2+‖z‖+1)] at t
  have e := norm_sub_le z (1:ℂ)
  rw [norm_one] at e
  have b : ‖z-1‖ ≤ ‖z‖^2+‖z‖+1 := by linarith [sq_nonneg ‖z‖]
  apply le_of_mul_le_mul_right _ (by positivity : 0<‖z‖^2+‖z‖+1)
  rw [mul_comm ‖G z‖]
  exact t.trans (mul_le_mul_of_nonneg_right b (norm_nonneg _))

lemma upper (z : ℂ) : ‖z‖ ≤ 1+gap z := by unfold gap; linarith [le_abs_self (‖z‖-1)]

lemma denom (z : ℂ) : ‖z‖^2 ≤ 2*‖G z‖+2 := by
  have e : z^2=G z-(z+1) := by unfold G; ring
  have b := norm_sub_le (G z) (z+1)
  rw [←e,norm_pow] at b
  have c := norm_add_le z 1
  rw [norm_one] at c
  linarith [upper z,gap_two z]

#print axioms gap_one
#print axioms gap_two
#print axioms upper
#print axioms denom
end
end SigmaSpin
