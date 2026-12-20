import SigmaPackBoxTriangle

/-! Choose the number of tests so that they exceed the capacity of the initial box. -/

namespace SigmaPackBox
noncomputable section
open Filter Finset
open scoped Classical
variable {m n r d B K : ℕ} {I : Type} [Fintype I]

def count (k r : ℕ) := (10*k+3)*r+1

lemma root {k : ℕ} (a : k ≠ 0) (h : K=Nat.nthRoot k n) (p : 2 ≤ K) :
    n ≤ K^(2*k) := by
  rw [pow_mul]
  suffices n < (K+1)^k from this.le.trans (Nat.pow_le_pow_left (by nlinarith only [p]) k)
  exact lt_of_not_ge fun s => (Nat.lt_succ_self K).not_ge
    (by simpa only [←h] using (Nat.le_nthRoot_iff a).mpr s)

lemma enough {k : ℕ} (a : k ≠ 0) (h : K=Nat.nthRoot k n) (p : 2 ≤ K)
    (b : B ≤ n^5) (t : count k r ≤ K) :
    (count k r*K*B+1)^r < K^(count k r) := by
  have v : B ≤ K^(10*k) := by
    apply b.trans
    rw [show 10*k=2*k*5 by omega,pow_mul]
    exact Nat.pow_le_pow_left (root a h p) _
  have j := Nat.mul_le_mul (Nat.mul_le_mul_right K t) v
  rw [←sq,←pow_add] at j
  have u : count k r*K*B+1 ≤ K^(10*k+3) := by
    rw [show 10*k+3=2+10*k+1 by omega,pow_succ]
    exact (Nat.succ_le_succ j).trans (by
      have z : 0 < K^(2+10*k) := pow_pos (by omega) _
      nlinarith only [z,p])
  exact (Nat.pow_le_pow_left u _).trans_lt (by
    rw [←pow_mul,count]
    exact Nat.pow_lt_pow_right (by omega) (by omega))

#print axioms root
#print axioms enough
end
end SigmaPackBox
