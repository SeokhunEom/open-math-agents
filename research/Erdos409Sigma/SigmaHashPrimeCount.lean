import SigmaHashLift

/-! Chebyshev estimates give a supply of primes in every sufficiently large interval between successive powers of sixteen. -/

namespace SigmaSieveHash
noncomputable section
open Finset Filter Real
open scoped Classical
variable {k m n D : ℕ}

lemma sixteen (n : ℕ) : Real.log ((16:ℝ)^n) = (4*n:ℝ)*Real.log 2 := by
  rw [show (16:ℝ) = 2^4 by norm_num,Real.log_pow,Real.log_pow]
  push_cast
  ring

lemma count_le : ∀ᶠ k : ℕ in atTop, (4*k:ℝ)*(Nat.primeCounting (16^k):ℝ) ≤ 3*16^k := by
  have a := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have b := (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 16 by norm_num)).eventually
    (Chebyshev.eventually_primeCounting_le a)
  filter_upwards [b,eventually_ge_atTop 1] with k h hk
  rw [show (16:ℝ)^k = ((16^k:ℕ):ℝ) by norm_cast,Nat.floor_natCast,
    show (4:ℝ) = 2^2 by norm_num,Real.log_pow] at h
  push_cast at h
  rw [sixteen,le_div_iff₀ (by positivity)] at h
  apply le_of_mul_le_mul_right _ a
  linarith

lemma count_ge (k : ℕ) :
    16^k - (4*k+1:ℝ) ≤ (4*k:ℝ)*(Nat.primeCounting (16^k):ℝ) := by
  rcases Nat.eq_zero_or_pos k with rfl|hk
  · simp
  have a := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have b : (1:ℝ) ≤ 16^k := one_le_pow₀ (by norm_num)
  have c : Real.log ((16:ℝ)^k+1) ≤ Real.log (16^k*2) :=
    Real.log_le_log (by positivity) (by linarith)
  rw [Real.log_mul (by positivity) (by norm_num),sixteen] at c
  have h := Chebyshev.pi_ge (16^k)
  push_cast at h
  rw [sixteen,div_le_iff₀ (by positivity)] at h
  apply le_of_mul_le_mul_right _ a
  linarith

lemma count_gap : ∀ᶠ k : ℕ in atTop, (16:ℝ)^k ≤ (4*((k:ℝ)+1))*
    ((Nat.primeCounting (16^(k+1)):ℝ) - Nat.primeCounting (16^k)) := by
  have a (j : ℕ) : 4*(j+1)+1 ≤ 5*(16:ℕ)^j := by
    induction j with
    | zero => decide
    | succ j ih => rw [pow_succ]; omega
  filter_upwards [count_le,eventually_ge_atTop 1] with k h b
  have u : 4*((k:ℝ)+1)+1 ≤ 5*16^k := by exact_mod_cast a k
  have y := count_ge (k+1)
  rw [pow_succ] at y
  push_cast at y
  have w : (1:ℝ) ≤ k := by exact_mod_cast b
  nlinarith [mul_le_mul_of_nonneg_right w (Nat.cast_nonneg (α := ℝ) (Nat.primeCounting (16^k)))]

#print axioms sixteen
#print axioms count_le
#print axioms count_ge
#print axioms count_gap
end
end SigmaSieveHash
