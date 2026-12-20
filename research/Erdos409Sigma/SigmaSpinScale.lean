import SigmaSpinMatch

/-! An input with three factors in the indicated range has ample size for the pair estimate. -/

namespace SigmaSpin
noncomputable section
open SigmaContact
open scoped Classical
variable {A Q R s z : ℂ} {B C M H : ℝ}
variable {a b c x y : ℂ}
variable {L i j p q r : ℕ} {S : ℝ}

lemma full (h : 4< S) (t : 4≤ L) (e : C< S) (g : Band S L p) (k : Band S L q)
    (m : Band S L r) : (C*S^(L+3))^3 < ‖source (p:ℂ) q r‖ := by
  have u : 1< S := by linarith
  have s : 0< S := by linarith
  have l : (C*S^(L+3))^3 < (S^(L+4))^3 := by
    have v := mul_lt_mul_of_pos_right e (show 0< S^(L+3) by positivity)
    rw [←pow_succ'] at v
    exact (Odd.strictMono_pow (by decide : Odd 3)) v
  apply l.trans_le
  rw [←pow_mul,source,norm_mul,norm_pow,norm_mul,Complex.norm_natCast,
    Complex.norm_natCast,Complex.norm_natCast]
  have w : (L+4)*3 ≤ (L+1)*5 := by omega
  refine (pow_le_pow_right₀ u.le w).trans ?_
  rw [pow_mul,show (S^(L+1))^5=S^(L+1)*(S^(L+1)*S^(L+1))^2 by ring]
  exact mul_le_mul g.1 (pow_le_pow_left₀ (by positivity)
    (mul_le_mul k.1 m.1 (by positivity) (by positivity)) _) (by positivity) (by positivity)

lemma weights (m : (A+1)*G Q*G R=1)
    (l : 2*(1+s)*(G Q*G R)^2=(Q+2)*G R+s*(R+2)*G Q) :
    (-2*(1+s))*firstTerm A+1*rootTerm Q+s*rootTerm R=0 := by
  have u := left_ne_zero_of_mul_eq_one m
  have q := right_ne_zero_of_mul u
  have r := right_ne_zero_of_mul_eq_one m
  have j : 1/(A+1)=G Q*G R :=
    (div_eq_iff (left_ne_zero_of_mul u)).mpr (by linear_combination m.symm)
  unfold firstTerm rootTerm
  rw [j]
  field_simp
  linear_combination -l

#print axioms full
#print axioms weights
end
end SigmaSpin
