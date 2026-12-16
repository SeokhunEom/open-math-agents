import SigmaTrackHitting

/-! A height bound of twenty-eight ninths forces the ten-ninths coordinate bounds. -/

namespace SigmaTrackGrowth
noncomputable section
open Filter Finset ArithmeticFunction SigmaVojta.Orbit
open SigmaTrack (size Good)
open scoped ArithmeticFunction.sigma Nat Classical
variable {x : ℕ → ℕ} {a q n C K N M J L T j i k b r : ℕ} {V : Finset ℕ}

lemma narrow (p : 0 < N) (h : (a*q^2)^9 ≤ N^28) (d : N < a) (e : N < q) :
    a^9 ≤ N^10 ∧ q^9 ≤ N^10 := by
  rw [mul_pow,←pow_mul] at h
  have u : N^(2*9) ≤ q^(2*9) := Nat.pow_le_pow_left e.le _
  refine ⟨Nat.le_of_mul_le_mul_right ?_ (show 0<N^(2*9) by positivity),
    Nat.le_of_mul_le_mul_left ?_ (show 0<N^(2*9) by positivity)⟩
  · rw [←pow_add]
    exact (Nat.mul_le_mul_left _ u).trans h
  rw [←pow_add]
  have t : N^(2*9) ≤ a^9*q^9 := by
    rw [←mul_pow,pow_mul]
    exact Nat.pow_le_pow_left (by rw [sq];exact Nat.mul_le_mul d.le e.le) _
  apply (Nat.mul_le_mul_right (q^9) t).trans
  rw [mul_assoc,←pow_add]
  exact h

#print axioms narrow
end
end SigmaTrackGrowth
