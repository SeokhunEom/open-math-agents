import SigmaHashSupply

/-! Average the uncovered collisions over primes and absorb the already covered contribution. -/

namespace SigmaSieveHash
noncomputable section
open Finset Filter Real
open scoped Classical
variable {k m n D : ℕ}

lemma amortize {B C K M : ℕ} {P : Finset ℕ} {s g : ℕ → ℕ}
    (hb : 0 < B) (h : 1 ≤ (C:ℝ)*∑ p ∈ P, (p:ℝ)⁻¹)
    (u : ∀ p ∈ P, B ≤ p ∧ M*M ≤ 4*K*p*g p + 2*M*s p)
    (b : 4*C*(∑ p ∈ P,s p) ≤ M*B) :
    M*M ≤ 8*C*K*∑ p ∈ P,g p := by
  have l (p) (v : p ∈ P) :
      (B:ℝ)*M*M*(p:ℝ)⁻¹ ≤ 4*(B:ℝ)*K*g p + 2*(M:ℝ)*s p := by
    have r : (B:ℝ) ≤ p := by exact_mod_cast (u p v).1
    have y : (M:ℝ)*M ≤ 4*K*p*g p + 2*M*s p := by exact_mod_cast (u p v).2
    have t : 0 < (p:ℝ) := lt_of_lt_of_le (by positivity) r
    rw [←div_eq_mul_inv,div_le_iff₀ t]
    nlinarith [mul_le_mul_of_nonneg_left y (Nat.cast_nonneg (α := ℝ) B),
      mul_le_mul_of_nonneg_left r (show (0:ℝ) ≤ 2*M*s p by positivity)]
  have z := Finset.sum_le_sum l
  rw [sum_add_distrib,←mul_sum,←mul_sum,←mul_sum] at z
  have q : 4*(C:ℝ)*(∑ p ∈ P,(s p:ℝ)) ≤ (M:ℝ)*B := by exact_mod_cast b
  have a := mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ B*M*M by positivity)
  have v := mul_le_mul_of_nonneg_left z (Nat.cast_nonneg (α := ℝ) C)
  have t := mul_le_mul_of_nonneg_left q (Nat.cast_nonneg (α := ℝ) M)
  have e : (M:ℝ)*M ≤ 8*C*K*∑ p ∈ P,(g p:ℝ) := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < B by positivity)
    linarith
  exact_mod_cast e

#print axioms amortize
end
end SigmaSieveHash
