import SigmaTrackGrowthSum

/-! A factor of 256 covers a fourfold decrease in index for the claimed power. -/

namespace SigmaTrackGrowth
noncomputable section
open Filter Finset ArithmeticFunction SigmaVojta.Orbit
open SigmaTrack (size Good)
open scoped ArithmeticFunction.sigma Nat Classical
variable {x : ℕ → ℕ} {a q n C K N M J L T j i k b r : ℕ} {V : Finset ℕ}

lemma descend (g : ∀ j ≤ J,K^28*x j^9 ≤ j^28 → ∃ b < j,j ≤ 4*b ∧ 256*x b ≤ x j) :
    ∀ j ≤ J,j^28 < K^28*x j^9 := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro r
    by_contra! z
    obtain ⟨b,m,h,w⟩ := g j r z
    have e : j^28 ≤ 256^9*b^28 :=
      (Nat.pow_le_pow_left h _).trans (by rw [mul_pow];exact Nat.mul_le_mul_right _ (by decide))
    have y := e.trans_lt (Nat.mul_lt_mul_of_pos_left (ih b m (m.le.trans r)) (by decide))
    rw [mul_left_comm,←mul_pow] at y
    exact y.not_ge ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left w _)).trans z)

#print axioms descend
end
end SigmaTrackGrowth
