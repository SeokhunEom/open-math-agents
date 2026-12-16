import SigmaTrackGrowthDescent

/-! Absorb fixed powers of the logarithm into a single factor of the index. -/

namespace SigmaTrackGrowth
noncomputable section
open Filter Finset ArithmeticFunction SigmaVojta.Orbit
open SigmaTrack (size Good)
open scoped ArithmeticFunction.sigma Nat Classical
variable {x : ℕ → ℕ} {a q n C K N M J L T j i k b r : ℕ} {V : Finset ℕ}

lemma saving (K d : ℕ) : ∀ᶠ j in atTop,(K*size j)^d ≤ j := by
  obtain ⟨D,g⟩ := SigmaSieve.log_small (10*d)
  filter_upwards [eventually_ge_atTop D,eventually_ge_atTop (K^(2*d))] with j a b
  have e := g (j^5) (a.trans (Nat.le_self_pow (by decide) _))
  have v : size j^(2*d) ≤ j := by
    apply (Nat.pow_le_pow_iff_left (by decide : 5≠0)).mp
    rw [←pow_mul,show 2*d*5=10*d by omega]
    exact e
  apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
  rw [←pow_mul,Nat.mul_comm d 2,mul_pow,sq j]
  exact Nat.mul_le_mul b v

lemma trim {d : ℕ} (t : 0 < d) (g : j^28 < (K*size j)^28*a^9)
    (r : (K*size j)^(28*d) ≤ j) : j^(28*d-1) < a^(9*d) := by
  have e := Nat.pow_lt_pow_left g t.ne'
  rw [←pow_mul,mul_pow,←pow_mul,←pow_mul] at e
  apply Nat.lt_of_mul_lt_mul_left (a:=j)
  rw [←pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ 28*d)]
  exact e.trans_le (Nat.mul_le_mul_right _ r)

#print axioms saving
#print axioms trim
end
end SigmaTrackGrowth
