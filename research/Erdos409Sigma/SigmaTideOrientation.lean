import SigmaTidePrime

/-! A prime polynomial is uniquely determined among its associates by positivity at a fixed integer. -/

namespace SigmaTide
noncomputable section
open Polynomial Finset
open scoped Classical
variable {P Q R A B F G : ℤ[X]} {z w : ℂ} {r s : ℝ} {t u : ℤ} {k j n m : ℕ}

def Oriented (u : ℤ) (P : ℤ[X]) := Prime P ∧ 0< eval u P

lemma Oriented.same (h : Oriented u P) (a : Oriented u Q) (d : P∣Q) : P=Q := by
  obtain ⟨b,w⟩ := (h.1.dvd_prime_iff_associated a.1).mp d
  obtain ⟨v,m,k⟩ := Polynomial.isUnit_iff.mp b.isUnit
  rw [←k] at w
  rcases Int.isUnit_iff.mp m with e|e
  · rwa [e,map_one,mul_one] at w
  rw [e,map_neg,map_one,mul_neg_one] at w
  have g := a.2
  rw [←w,eval_neg] at g
  exact (not_lt.mpr (neg_nonpos.mpr h.2.le) g).elim

lemma Oriented.one (h : Oriented u P) : P≠1 :=
  fun e => h.1.not_isUnit (e.symm ▸ isUnit_one)

lemma Oriented.nodiv (h : Oriented u P) (a : Q=1 ∨ Oriented u Q) (e : P≠Q) : ¬P∣Q := by
  rintro d
  rcases a with rfl|a
  · exact h.1.not_isUnit (isUnit_of_dvd_one d)
  exact e (h.same a d)

lemma Oriented.pos (h : P=1 ∨ Oriented u P) : 0< eval u P := by
  rcases h with rfl|h
  · simp
  exact h.2

#print axioms Oriented
#print axioms Oriented.same
#print axioms Oriented.one
#print axioms Oriented.nodiv
#print axioms Oriented.pos
end
end SigmaTide
