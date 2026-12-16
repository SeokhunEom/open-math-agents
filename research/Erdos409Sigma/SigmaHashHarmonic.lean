import SigmaHashPrimeCount

/-! Each geometric interval contributes a lower bound for the sum of reciprocal primes. -/

namespace SigmaSieveHash
noncomputable section
open Finset Filter Real
open scoped Classical
variable {k m n D : ℕ}

def primes (a b : ℕ) : Finset ℕ := Nat.primesLE b \ Nat.primesLE a

lemma mem {a b p : ℕ} : p ∈ primes a b ↔ p.Prime ∧ a < p ∧ p ≤ b := by
  simp only [primes,Finset.mem_sdiff,Nat.mem_primesLE]
  grind

def harmonic (n : ℕ) := ∑ p ∈ Nat.primesLE n, (p:ℝ)⁻¹

lemma difference {a b : ℕ} (le : a ≤ b) :
    harmonic b - harmonic a = ∑ p ∈ primes a b, (p:ℝ)⁻¹ := by
  apply sub_eq_iff_eq_add.mpr
  exact (sum_sdiff (Nat.primesLE_mono le)).symm

lemma block : ∀ᶠ k : ℕ in atTop, 1 ≤ 64*((k:ℝ)+1)*
    (harmonic (16^(k+1)) - harmonic (16^k)) := by
  filter_upwards [count_gap] with k h
  have le : (16:ℕ)^k ≤ 16^(k+1) := Nat.pow_le_pow_right (by decide) (by omega)
  let P := primes (16^k) (16^(k+1))
  have z : (P.card:ℝ) = (Nat.primeCounting (16^(k+1)):ℝ) - Nat.primeCounting (16^k) := by
    unfold P primes
    rw [card_sdiff_of_subset (Nat.primesLE_mono le),
      Nat.cast_sub (card_le_card (Nat.primesLE_mono le)),
      Nat.primesLE_card_eq_primeCounting,Nat.primesLE_card_eq_primeCounting]
  rw [←z] at h
  have a : (P.card:ℝ) ≤ 16^(k+1)*∑ p ∈ P,(p:ℝ)⁻¹ := by
    rw [mul_sum,show (P.card:ℝ) = ∑ _p ∈ P,(1:ℝ) by simp]
    apply sum_le_sum
    intro p t
    have r : 0 < (p:ℝ) := by exact_mod_cast (mem.mp t).1.pos
    rw [←div_eq_mul_inv,le_div_iff₀ r,one_mul]
    exact_mod_cast (mem.mp t).2.2
  rw [difference le]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 16^k by positivity)
  refine (mul_one _).le.trans (h.trans ?_)
  refine (mul_le_mul_of_nonneg_left a (by positivity)).trans ?_
  unfold P
  exact le_of_eq (by ring)

#print axioms mem
#print axioms difference
#print axioms block
end
end SigmaSieveHash
