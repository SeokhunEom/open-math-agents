import SigmaSpinSpacing

/-! Powers of ratios in one narrow band cannot coincide at different bounded exponents. -/

namespace SigmaSpin
noncomputable section
open SigmaContact
open scoped Classical
variable {A Q R s z : ℂ} {B C M H : ℝ}
variable {a b c x y : ℂ}
variable {L i j p q r : ℕ} {S : ℝ}

lemma earlier (h : 1< S) (e : S^L< B) (u : C< S^(L+3)) (v : 0< C)
    (i₀ : 0< i) (b : 3*i≤ L) (t : i< j) :
    C^i < B^j := by
  have p : 0< S := by linarith
  have l : (L+3)*i ≤ L*j := by
    rw [add_mul]
    exact (Nat.add_le_add_left b _).trans (by rw [←Nat.mul_succ]; exact Nat.mul_le_mul_left L t)
  refine (pow_lt_pow_left₀ u v.le i₀.ne').trans_le ?_
  rw [←pow_mul]
  refine (pow_le_pow_right₀ h.le l).trans ?_
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) e.le _

lemma matching (h : 1< S) (u : S^L< B ∧ B< S^(L+3))
    (v : S^L< C ∧ C< S^(L+3)) (i₀ : 0< i) (j₀ : 0< j) (a : 3*i≤ L) (b : 3*j≤ L)
    (e : B^i=C^j ∨ B^i*C^j=1) : B=C := by
  have x : 1< B := lt_of_le_of_lt (one_le_pow₀ h.le) u.1
  have y : 1< C := lt_of_le_of_lt (one_le_pow₀ h.le) v.1
  have p : 0< B := by linarith
  have q : 0< C := by linarith
  rcases e with e|e
  · have w : i=j := by
      rcases lt_trichotomy i j with t|t|t
      · exact ((earlier h v.1 u.2 p i₀ a t).ne e).elim
      · exact t
      exact ((earlier h u.1 v.2 q j₀ b t).ne e.symm).elim
    subst j
    rcases lt_trichotomy B C with t|t|t
    · exact ((pow_lt_pow_left₀ t p.le i₀.ne').ne e).elim
    · exact t
    exact ((pow_lt_pow_left₀ t q.le i₀.ne').ne e.symm).elim
  have t := one_lt_mul_of_lt_of_le (one_lt_pow₀ x i₀.ne') (one_le_pow₀ y.le (n:=j))
  exact (t.ne' e).elim

#print axioms earlier
#print axioms matching
end
end SigmaSpin
