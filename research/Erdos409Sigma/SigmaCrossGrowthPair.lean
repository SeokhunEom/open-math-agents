import SigmaCrossGrowthHeavy

/-! Large cofactor products force the two consecutive square bases into a short range. -/

namespace SigmaCrossGrowth
noncomputable section
open Filter Finset ArithmeticFunction SigmaVojta.Orbit
open SigmaTrack (size)
open SigmaTrackGrowth (length total disjoint saving)
open SigmaCrossSeries (Good)
open scoped ArithmeticFunction.sigma Nat Classical
variable {x : ℕ → ℕ} {a q n C K N M J L T j i k b r α β γ : ℕ} {V : Finset ℕ}
variable {d e a' q' : ℕ} {U S : Finset ℕ}

lemma price (p : 0<q) (t : 0<r) (f : a*q^2 ≤ J) (g : a'*r^2≤J)
    (u : N^(2*(β+α)) < (a*a')^β) :
    N^(β+α)*(q*r)^β < J^β := by
  apply lt_of_pow_lt_pow_left' (n:=2)
  calc
    _ = N^(2*(β+α))*((q*r)^2)^β := by rw [mul_pow,←pow_mul,←pow_mul,←pow_mul];ring_nf
    _ < (a*a')^β*((q*r)^2)^β := Nat.mul_lt_mul_of_pos_right u (by positivity)
    _ = ((a*q^2)*(a'*r^2))^β := by rw [←mul_pow];congr 1;ring
    _ ≤ _ := by
      rw [←pow_mul,mul_comm β,pow_mul,sq J]
      exact Nat.pow_le_pow_left (Nat.mul_le_mul f g) _

lemma short (h : 0<β) (t : N^(β+(β-1))*(q*r)^β < J^β)
    (cap : J^β ≤ N^(4*β+d)) : (q*r)^β < N^(2*β+d+1) := by
  apply Nat.lt_of_mul_lt_mul_left (a:=N^(β+(β-1)))
  rw [←pow_add,show β+(β-1)+(2*β+d+1)=4*β+d by omega]
  exact t.trans_le cap

#print axioms price
#print axioms short
end
end SigmaCrossGrowth
