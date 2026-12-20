import Mathlib

/-! An integral level between the near-quintic height and the level arising from a subpower loss. -/

namespace SigmaQuint
noncomputable section
open Filter Finset
open scoped Classical
variable {n x b d k : ℕ} {u : Ultrafilter ℕ} {N J : ℕ → ℕ}

def floor (d n : ℕ) := Nat.nthRoot (5*d+1) (n^(5*d))

lemma upper (h : n^(5*d) ≤ b^(5*d+1)) : floor d n ≤ b := by
  apply (Nat.pow_le_pow_iff_left (Nat.succ_ne_zero (5*d))).mp
  exact (Nat.pow_nthRoot_le (.inl (Nat.succ_ne_zero _))).trans h

lemma le (d n : ℕ) (p : 0< n) : floor d n ≤ n :=
  upper (Nat.pow_le_pow_right p (Nat.le_succ _))

lemma estimate (p : 0< n) :
    n^(5*d) ≤ 2^(5*d+1)*floor d n^(5*d+1) := by
  have a : 1 ≤ floor d n :=
    (Nat.le_nthRoot_iff (Nat.succ_ne_zero (5*d))).mpr (by rw [one_pow];exact pow_pos p _)
  have t : ¬(floor d n+1)^(5*d+1)≤ n^(5*d) :=
    mt (Nat.le_nthRoot_iff (Nat.succ_ne_zero _)).mpr (Nat.not_succ_le_self _)
  rw [←mul_pow]
  exact (lt_of_not_ge t).le.trans (Nat.pow_le_pow_left (by omega) _)

lemma charge {e : ℕ} (p : 0< n) (q : 2^((5*d+1)*e) ≤ n)
    (h : x*n ≤ n^((5*d)*e)) : x ≤ floor d n^((5*d+1)*e) := by
  have w := Nat.pow_le_pow_left (estimate (d:=d) p) e
  rw [mul_pow,←pow_mul,←pow_mul,←pow_mul] at w
  apply Nat.le_of_mul_le_mul_left _ p
  rw [mul_comm n x]
  exact (h.trans w).trans (Nat.mul_le_mul_right _ q)

#print axioms upper
#print axioms le
#print axioms estimate
#print axioms charge
end
end SigmaQuint
