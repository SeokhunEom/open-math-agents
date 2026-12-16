import SigmaTrackGrowthHit
import SigmaTrackGrowthDisjoint
import SigmaTrackGrowthSum

/-! Disjoint exceptional states and the sum estimate force a large jump. -/

namespace SigmaTrackGrowth
noncomputable section
open Filter Finset ArithmeticFunction SigmaVojta.Orbit
open SigmaTrack (size Good)
open scoped ArithmeticFunction.sigma Nat Classical
variable {x : ℕ → ℕ} {a q n C K N M J L T j i k b r : ℕ} {V : Finset ℕ}

theorem jump (s : Chain x) (ns : ∀ i,¬Squarefree (x i)) (p : 3 ≤ N)
    (g : V.card < N) (w : Hits N M V)
    (a : b+256*N*length M ≤ j) (c : x j^9 ≤ N^28) :
    256*x b ≤ x j := by
  let L := length M
  let y (i : ℕ) := x (b+i*L)
  have m : Monotone y := fun _ _ e =>
    s.inc.monotone (Nat.add_le_add_left (Nat.mul_le_mul_right L e) b)
  have r : y (256*N) ≤ x j := s.inc.monotone a
  have z : y 0=x b := by simp [y]
  rw [←z]
  apply le_trans _ r
  apply total m (by omega)
  apply lt_of_le_of_lt _ g
  apply disjoint (L:=L) (b:=b) s.inc
  intro i h
  obtain ⟨u,f⟩ := mem_filter.mp h
  have k := mem_range.mp u
  have e : b+i*L+length M=b+(i+1)*L := by rw [Nat.succ_mul,add_assoc b (i*L)]
  apply hit s ns p w
  · rw [e]
    exact (Nat.pow_le_pow_left ((m k).trans r) _).trans c
  rw [e]
  exact f.trans_le (m (Nat.zero_le i))

#print axioms jump
end
end SigmaTrackGrowth
