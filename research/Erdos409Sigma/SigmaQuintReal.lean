import SigmaQuintAmplify

/-! Choose an integral denominator above the requested exponent and pass the height inequality to real powers. -/

namespace SigmaQuint
noncomputable section
open Filter Finset
open scoped Classical
variable {n x b d k : ℕ} {u : Ultrafilter ℕ} {N J : ℕ → ℕ}
open SigmaVojta.Orbit (Chain strict_step Allowed)
open ArithmeticFunction
open scoped ArithmeticFunction.sigma
variable {C : ℕ}

lemma denominator {r : ℝ} (h : r<5) :
    ∃ d : ℕ, 0< d ∧ r*d ≤ ((5*d-1:ℕ):ℝ) := by
  obtain ⟨d,q⟩ := exists_nat_gt (1/(5-r))
  have a : 0 < 5-r := by linarith
  have w : 0 < (d:ℝ) := lt_trans (by positivity) q
  have e : 0 < d := by exact_mod_cast w
  refine ⟨d,e,?_⟩
  rw [Nat.cast_sub (by omega : 1 ≤ 5*d)]
  push_cast
  linarith only [(div_lt_iff₀ a).mp q]

lemma real_estimate {r : ℝ} (e : r*d ≤ ((5*d-1:ℕ):ℝ)) (p : 0< n)
    (h : C^d*n^(5*d-1) < x^d) : (C:ℝ)*(n:ℝ)^r < x := by
  by_contra! y
  have b := pow_le_pow_left₀ (by positivity) y d
  rw [mul_pow,←Real.rpow_mul_natCast (Nat.cast_nonneg n)] at b
  have k : (1:ℝ) ≤ n := by exact_mod_cast p
  have t := b.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le k e)
    (by positivity))
  rw [Real.rpow_natCast] at t
  exact h.not_ge (by exact_mod_cast t)

#print axioms denominator
#print axioms real_estimate
end
end SigmaQuint
