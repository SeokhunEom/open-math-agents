import SigmaQuintThreshold

/-! The same level suffices for the fifth-power cap and for the logarithmic comparison with the sampling scale. -/

namespace SigmaQuint
noncomputable section
open Filter Finset
open scoped Classical
variable {n x b d k : ℕ} {u : Ultrafilter ℕ} {N J : ℕ → ℕ}

lemma fifth (a : 0< d) (q : 2^((5*d+1)*(5*d)) ≤ n) (h : x^d ≤ n^(5*d-1)) :
    x ≤ floor d n^5 := by
  have p : 0< n := (pow_pos (by decide : 0<2) _).trans_le q
  apply (Nat.pow_le_pow_iff_left (Nat.mul_pos a (Nat.succ_pos (5*d))).ne').mp
  rw [pow_mul x,←pow_mul (floor d n),show 5*(d*(5*d+1))=(5*d+1)*(5*d) by ring]
  apply charge p q
  have e : (5*d-1)*(5*d+1)+1=5*d*(5*d) := by
    rw [Nat.sub_mul,Nat.mul_add (5*d) (5*d) 1,mul_one,one_mul]
    have f : 1 ≤ 5*d*(5*d) := Nat.mul_pos (by omega) (by omega)
    omega
  rw [←e,pow_succ n,pow_mul n]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h _)

lemma lower (a : 0< d) (q : 2^((5*d+1)*2) ≤ n) : n≤ floor d n^2 := by
  have p : 0< n := (pow_pos (by decide : 0<2) _).trans_le q
  apply (Nat.pow_le_pow_iff_left (Nat.succ_ne_zero (5*d))).mp
  rw [←pow_mul,mul_comm 2]
  apply charge p q
  rw [←pow_succ]
  exact Nat.pow_le_pow_right p (by omega)

lemma top (a : 0< d) : Tendsto (floor d) atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  filter_upwards [eventually_ge_atTop (k^2),eventually_ge_atTop (2^((5*d+1)*2))]
    with n h e
  exact (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp (h.trans (lower a e))

#print axioms fifth
#print axioms lower
#print axioms top
end
end SigmaQuint
