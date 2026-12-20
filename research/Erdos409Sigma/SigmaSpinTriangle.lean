import SigmaSpinBounds

/-! If two weighted terms are small, their linear relation controls all three. -/

namespace SigmaSpin
noncomputable section
open SigmaContact
open scoped Classical
variable {A Q R s z : ℂ} {B C M H : ℝ}
variable {a b c x y : ℂ}

def scale (a b c : ℂ) := 1+‖b/a‖+‖c/a‖+‖a/b‖+‖c/b‖+‖a/c‖+‖b/c‖

lemma tall (a b c : ℂ) : 1 ≤ scale a b c := by
  unfold scale
  linarith [norm_nonneg (b/a),norm_nonneg (c/a),norm_nonneg (a/b),norm_nonneg (c/b),
    norm_nonneg (a/c),norm_nonneg (b/c)]

lemma third (u : a≠0) (g : a*x+b*y+c*z=0) (s : ‖b/a‖+‖c/a‖≤ C)
    (n : 0≤ H) (h : ‖y‖≤ H) (k : ‖z‖≤ H) : ‖x‖≤ C*H := by
  have e : -x=b/a*y+c/a*z := by
    field_simp
    linear_combination -g
  rw [←norm_neg x,e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left h (norm_nonneg _))
    (mul_le_mul_of_nonneg_left k (norm_nonneg _))) ?_
  rw [←add_mul]
  exact mul_le_mul_of_nonneg_right s n

lemma three (l : a≠0) (m : b≠0) (n : c≠0)
    (g : a*x+b*y+c*z=0) (p : 0≤ H)
    (e : (‖y‖≤ H ∧ ‖z‖≤ H) ∨ (‖x‖≤ H ∧ ‖z‖≤ H) ∨ (‖x‖≤ H ∧ ‖y‖≤ H)) :
    ‖x‖≤ scale a b c*H ∧ ‖y‖≤ scale a b c*H ∧ ‖z‖≤ scale a b c*H := by
  have h := le_mul_of_one_le_left p (tall a b c)
  have h₁ := norm_nonneg (b/a)
  have h₂ := norm_nonneg (c/a)
  have h₃ := norm_nonneg (a/b)
  have h₄ := norm_nonneg (c/b)
  have h₅ := norm_nonneg (a/c)
  have h₆ := norm_nonneg (b/c)
  rcases e with ⟨u,v⟩|⟨u,v⟩|⟨u,v⟩
  · exact ⟨third l g (by unfold scale; linarith) p u v,u.trans h,v.trans h⟩
  · exact ⟨u.trans h,third m (b:=a) (c:=c) (by linear_combination g)
      (by unfold scale; linarith) p u v,v.trans h⟩
  exact ⟨u.trans h,v.trans h,third n (b:=a) (c:=b) (by linear_combination g)
    (by unfold scale; linarith) p u v⟩

#print axioms tall
#print axioms third
#print axioms three
end
end SigmaSpin
