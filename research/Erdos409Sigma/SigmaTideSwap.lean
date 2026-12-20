import SigmaTideUnique

/-! The only ambiguity in a polynomial transition is swapping the two squared primes. -/

namespace SigmaTide
noncomputable section
open Polynomial Finset
open scoped Classical
variable {P Q R A B F G : ℤ[X]} {z w : ℂ} {r s : ℝ} {t u : ℤ} {k j n m : ℕ}
variable {S T : ℤ[X]}

lemma Plan.unique (h : Plan u A Q R) (g : Plan u B S T)
    (v : input A Q R=input B S T) :
    A=B ∧ ((Q=S ∧ R=T) ∨ (Q=T ∧ R=S)) := by
  obtain ⟨e,b⟩ := h.rigid g v
  refine ⟨e,?_⟩
  rcases h.q.1.dvd_or_dvd (show Q∣S*T by rw [←b];exact dvd_mul_right ..) with m|m
  · have n := h.q.same g.q m
    subst S
    exact .inl ⟨rfl,mul_left_cancel₀ h.q.1.ne_zero b⟩
  have n : Q=T := by
    rcases g.rr with j|j
    · rw [j] at m
      exact (h.q.1.not_isUnit (isUnit_of_dvd_one m)).elim
    exact h.q.same j m
  subst T
  rw [mul_comm S] at b
  exact .inr ⟨rfl,mul_left_cancel₀ h.q.1.ne_zero b⟩

lemma Plan.deterministic (h : Plan u A Q R) (g : Plan u B S T)
    (v : input A Q R=input B S T) : output A Q R=output B S T := by
  rcases h.unique g v with ⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · rfl
  by_cases e : Q=R
  · rw [e]
  simp only [output,part,h.q.one,g.q.one,e,Ne.symm e,↓reduceIte,mul_comm (geom Q 2)]

#print axioms Plan.unique
#print axioms Plan.deterministic
end
end SigmaTide
