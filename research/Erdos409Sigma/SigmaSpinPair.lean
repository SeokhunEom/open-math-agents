import SigmaSpinTriangle
import SigmaContactFrequencies

/-! Two of the three complex coordinates at a critical point must be close to the unit circle. -/

namespace SigmaSpin
noncomputable section
open SigmaContact
open scoped Classical
variable {A Q R s z : ℂ} {B C M H : ℝ}
variable {a b c x y : ℂ}

lemma source_bound (m : (A+1)*G Q*G R=1) (n : 1≤ H)
    (u : ‖firstTerm A‖≤ H) (v : ‖rootTerm Q‖≤ H) (w : ‖rootTerm R‖≤ H) :
    ‖source A Q R‖≤(6*H)^3 := by
  have m₀ : (A+1)*G Q≠0 := left_ne_zero_of_mul_eq_one m
  have e := grow_first (left_ne_zero_of_mul m₀) n u
  have f := grow_root (right_ne_zero_of_mul m₀) n v
  have g := grow_root (right_ne_zero_of_mul_eq_one m) n w
  have h := congrArg norm m
  rw [norm_mul,norm_mul,norm_one] at h
  rw [source,mul_pow,←mul_assoc,norm_mul,norm_mul,norm_pow,norm_pow]
  refine le_trans (mul_le_mul (mul_le_mul e f (sq_nonneg _) (by positivity)) g
    (sq_nonneg _) (by positivity)) ?_
  exact le_of_eq (by linear_combination (6*H)^3*h)

def constant (a b c : ℂ) := 24*scale a b c

theorem pair (m : (A+1)*G Q*G R=1)
    (l : a≠0) (n : b≠0) (o : c≠0)
    (g : a*firstTerm A+b*rootTerm Q+c*rootTerm R=0)
    (e : 1≤ B) (h : (constant a b c * B)^3 < ‖source A Q R‖) :
    (Near B A ∧ Near B Q) ∨ (Near B A ∧ Near B R) ∨ (Near B Q ∧ Near B R) := by
  have m₀ : (A+1)*G Q≠0 := left_ne_zero_of_mul_eq_one m
  have t := far_first (left_ne_zero_of_mul m₀) e
  have u := far_root (right_ne_zero_of_mul m₀) e
  have v := far_root (right_ne_zero_of_mul_eq_one m) e
  by_contra r
  have w : (‖rootTerm Q‖≤4*B ∧ ‖rootTerm R‖≤4*B) ∨
      (‖firstTerm A‖≤4*B ∧ ‖rootTerm R‖≤4*B) ∨
      (‖firstTerm A‖≤4*B ∧ ‖rootTerm Q‖≤4*B) := by tauto
  have b₀ : 1≤4*B := by linarith
  obtain ⟨x,y,z⟩ := three l n o g (by linarith) w
  have q := source_bound m (one_le_mul_of_one_le_of_one_le (tall ..) b₀) x y z
  rw [show 6*(scale a b c*(4*B))=constant a b c*B by unfold constant;ring] at q
  exact h.not_ge q

#print axioms source_bound
#print axioms pair
end
end SigmaSpin
