import SigmaSpinDistance

/-! Bounds on both logarithmic derivatives and the size of the original product. -/

namespace SigmaSpin
noncomputable section
open SigmaContact
open scoped Classical
variable {A Q R s z : ℂ} {B C M H : ℝ}

def firstTerm (z : ℂ) := 1/(z+1)
def rootTerm (z : ℂ) := (z+2)/G z
def Near (B : ℝ) (z : ℂ) : Prop := B*gap z ≤ 1

lemma far_first (g : z+1≠0) (e : 1≤ B) (h : ¬Near B z) :
    ‖firstTerm z‖ ≤ 4*B := by
  unfold firstTerm
  rw [norm_div,norm_one,div_le_iff₀ (norm_pos_iff.mpr g)]
  exact (not_le.mp h).le.trans (mul_le_mul (by linarith) (gap_one z)
    (abs_nonneg _) (by linarith))

lemma far_root (g : G z≠0) (e : 1≤ B) (h : ¬Near B z) :
    ‖rootTerm z‖ ≤ 4*B := by
  unfold rootTerm
  rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr g)]
  have m := (not_le.mp h).le.trans
    (mul_le_mul_of_nonneg_left (gap_two z) (by linarith : 0≤ B))
  have w := norm_add_le z (2:ℂ)
  rw [Complex.norm_two] at w
  linarith [upper z,gap_two z, mul_le_mul_of_nonneg_right e (norm_nonneg (G z))]

lemma grow_first (g : z+1≠0) (e : 1≤ H) (h : ‖firstTerm z‖≤ H) :
    ‖z‖ ≤ 6*H*‖z+1‖ := by
  unfold firstTerm at h
  rw [norm_div,norm_one,div_le_iff₀ (norm_pos_iff.mpr g)] at h
  linarith [upper z,gap_one z,mul_le_mul_of_nonneg_right e (norm_nonneg (z+1))]

lemma grow_root (g : G z≠0) (e : 1≤ H) (h : ‖rootTerm z‖≤ H) :
    ‖z‖^2 ≤ 6*H*‖G z‖ := by
  unfold rootTerm at h
  rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr g)] at h
  have a := norm_sub_le (z+2) z
  rw [add_sub_cancel_left,Complex.norm_two] at a
  linarith [denom z,upper z,gap_two z,mul_le_mul_of_nonneg_right e (norm_nonneg (G z))]

#print axioms far_first
#print axioms far_root
#print axioms grow_first
#print axioms grow_root
end
end SigmaSpin
