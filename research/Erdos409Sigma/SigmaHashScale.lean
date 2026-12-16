import SigmaHashAverage

/-! Translate the scaled deviations into cardinality comparisons for the full sample and for small tests. -/

namespace SigmaHash
noncomputable section
open Finset
open scoped Classical
variable {Ω I R T H : Type} [Fintype Ω] {p : ℕ}

def cost (T : Type) [Fintype T] (k : ℕ) := (8*k)^2 * Fintype.card (Set T)

lemma cost_pos (T : Type) [Fintype T] {k : ℕ} (hk : 0 < k) : 0 < cost T k := by
  unfold cost
  exact Nat.mul_pos (by positivity) Fintype.card_pos

lemma lower {M k s n : ℕ} (h : |(8*k:ℤ)*((p:ℤ)*n-s)| ≤ M)
    (hk : 0 < k) (u : M ≤ 2*s) : M ≤ 4*p*n := by
  have v := (abs_le.mp h).1
  have a : (M:ℤ) ≤ 2*s := by exact_mod_cast u
  have b : (1:ℤ) ≤ k := by exact_mod_cast hk
  have t : (M:ℤ)*k ≤ 4*p*n*(k:ℤ) := by
    nlinarith [mul_le_mul_of_nonneg_left a (Int.natCast_nonneg k),
      mul_le_mul_of_nonneg_left b (Int.natCast_nonneg M)]
  apply Nat.le_of_mul_le_mul_right _ hk
  exact_mod_cast t

lemma upper {M k s n z : ℕ} (h : |(8*k:ℤ)*((p:ℤ)*n-s)| ≤ M)
    (hp : 0 < p) (u : 8*k*s ≤ M) (a : M ≤ 4*p*z) : k*n ≤ z := by
  have v := (abs_le.mp h).2
  have g : 8*(k:ℤ)*s ≤ M := by exact_mod_cast u
  have b : (M:ℤ) ≤ 4*p*z := by exact_mod_cast a
  have t : (p:ℤ)*(k*n) ≤ p*z := by linarith
  apply Nat.le_of_mul_le_mul_left _ hp
  exact_mod_cast t

#print axioms cost_pos
#print axioms lower
#print axioms upper
end
end SigmaHash
