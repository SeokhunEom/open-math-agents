import SigmaProductGrowthHit

/-! Absorb the logarithm and an arbitrary fixed multiplier by changing the exponent within the open range. -/

namespace SigmaProductGrowth
noncomputable section
open Filter Finset ArithmeticFunction SigmaVojta.Orbit
open SigmaTrack (size)
open SigmaTrackGrowth (length total disjoint saving)
open SigmaSeries (Good)
open scoped ArithmeticFunction.sigma Nat Classical
variable {x : ℕ → ℕ} {a q n C K N M J L T j i k b r α β γ : ℕ} {V : Finset ℕ}

lemma gain (C : ℕ)
    (h : j^(3*(9*β)+(9*α+2)) < (K*size j)^(3*(9*β)+(9*α+2))*a^(9*β))
    (p : C^9≤j) (s : (K*size j)^(3*(9*β)+(9*α+2))≤j) :
    C*j^(3*β+α) < a^β := by
  by_contra! t
  have b := Nat.pow_le_pow_left t 9
  rw [←pow_mul,mul_pow,←pow_mul,mul_comm β] at b
  apply h.not_ge
  apply (Nat.mul_le_mul s b).trans
  rw [show 3*(9*β)+(9*α+2)=(3*β+α)*9+2 by omega,pow_add,sq]
  exact (Nat.mul_le_mul_left j (Nat.mul_le_mul_right _ p)).trans_eq (by ring)

#print axioms gain
end
end SigmaProductGrowth
