import SigmaHashForce

/-! A lower bound for the total number of marks gives a positive proportion of points above the interpolation threshold. -/

namespace SigmaSieveHash
noncomputable section
open Finset Filter Real
open scoped Classical
variable {k m n D : ℕ}
variable {R I : Type} [Fintype I] {K p B C M : ℕ}
open SigmaHash SigmaPaint MvPolynomial
variable {H : Type} [Fintype H] {P : Finset ℕ} {E : ℕ}

lemma fraction {t Z : ℕ} (f : I → ℕ) (Y : I → Prop) [DecidablePred Y]
    (ht : 0 < t) (h : t*Fintype.card I ≤ 8*C*K*∑ i,f i)
    (b : ∀ i, f i ≤ t*E) (z : 16*C*K*Z ≤ t) (u : ∀ i,Z ≤ f i → Y i) :
    Fintype.card I ≤ 16*C*K*E*(univ.filter Y).card := by
  have v (i) : f i ≤ Z + if Y i then t*E else 0 := by
    split
    · exact (b i).trans (Nat.le_add_left _ _)
    next n => exact (le_of_not_ge (mt (u i) n)).trans (Nat.le_add_right _ _)
  have e := sum_le_sum (s := univ) fun i _ => v i
  rw [sum_add_distrib,←sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul,card_univ] at e
  have y := h.trans (Nat.mul_le_mul_left _ e)
  apply Nat.le_of_mul_le_mul_left _ ht
  linarith [Nat.mul_le_mul_right (Fintype.card I) z]

#print axioms fraction
end
end SigmaSieveHash
