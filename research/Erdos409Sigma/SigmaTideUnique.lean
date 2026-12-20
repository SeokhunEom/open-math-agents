import SigmaTideOrientation

/-! An oriented prime-power decomposition fixes the unsquared prime and the product of squared primes. -/

namespace SigmaTide
noncomputable section
open Polynomial Finset
open scoped Classical
variable {P Q R A B F G : ℤ[X]} {z w : ℂ} {r s : ℝ} {t u : ℤ} {k j n m : ℕ}
variable {S T : ℤ[X]}

structure Plan (u : ℤ) (A Q R : ℤ[X]) : Prop where
  a : Oriented u A
  q : Oriented u Q
  rr : R=1 ∨ Oriented u R
  aq : A≠Q
  ar : A≠R

lemma Plan.pos (h : Plan u A Q R) : 0< eval u (Q*R) := by
  rw [eval_mul]
  exact mul_pos h.q.2 (Oriented.pos h.rr)

lemma Plan.rigid (h : Plan u A Q R) (g : Plan u B S T)
    (v : input A Q R=input B S T) : A=B ∧ Q*R=S*T := by
  have e : A=B := by
    by_contra z
    have b := (h.a.1.dvd_or_dvd (show A∣B*(S*T)^2 from (show A∣input B S T by rw [←v];exact left))).resolve_left
      (h.a.nodiv (.inr g.a) z)
    obtain ⟨D,k⟩ := h.a.1.dvd_of_dvd_pow b
    unfold input at v
    have w : (Q*R)^2 = A*(B*D^2) := by
      apply mul_left_cancel₀ h.a.1.ne_zero
      rw [v,k]
      ring
    have f : A∣(Q*R)^2 := ⟨_,w⟩
    exact h.a.nodiv h.rr h.ar ((h.a.1.dvd_or_dvd (h.a.1.dvd_of_dvd_pow f)).resolve_left
      (h.a.nodiv (.inr h.q) h.aq))
  subst B
  refine ⟨rfl,?_⟩
  have p := sq_eq_sq_iff_eq_or_eq_neg.mp (mul_left_cancel₀ h.a.1.ne_zero v)
  apply p.resolve_right
  intro m
  have k := h.pos
  rw [m,eval_neg] at k
  exact (not_lt.mpr (neg_nonpos.mpr g.pos.le)) k

#print axioms Plan
#print axioms Plan.pos
#print axioms Plan.rigid
end
end SigmaTide
