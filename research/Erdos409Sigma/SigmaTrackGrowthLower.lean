import SigmaTrackGrowthBlock
import SigmaTrackGrowthScale
import SigmaTrackGrowthDescent

/-! A uniform twenty-eight ninths lower bound up to a logarithmic loss. -/

namespace SigmaTrackGrowth
noncomputable section
open Filter Finset ArithmeticFunction SigmaVojta.Orbit
open SigmaTrack (size Good)
open scoped ArithmeticFunction.sigma Nat Classical
variable {x : ℕ → ℕ} {a q n C K N M J L T j i k b r : ℕ} {V : Finset ℕ}

theorem growth : ∃ K : ℕ,0 < K ∧ ∀ {x : ℕ → ℕ},Chain x →
    (∀ i,¬Squarefree (x i)) → ∀ j,j^28 < (K*size j)^28*x j^9 := by
  obtain ⟨C,k,V,_,_,h⟩ := SigmaTrack.hitting
  obtain ⟨T,g⟩ := eventually_atTop.mp h
  let K := 1024*(4*C+6)*(T+4)
  refine ⟨K,by unfold K;positivity,?_⟩
  intro x s ns J
  let M := C*size J
  have p : 0 < length M := by unfold length;omega
  have a : 1024*length M*(T+4) ≤ K*size J := by
    have m : length M ≤ (4*C+6)*size J := by
      unfold length M
      rw [add_mul,mul_assoc]
      have : 0 < size J := Nat.succ_pos _
      omega
    apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 1024 m)).trans
    exact le_of_eq (by unfold K;ring)
  suffices ∀ j ≤ J,j^28 < (K*size J)^28*x j^9 from this J le_rfl
  apply descend
  intro j hj b
  obtain ⟨N,v,u,w,i,d,t,r⟩ := choose p (by omega) a (s.gt j) b
  obtain ⟨e,m⟩ := g N (by omega)
  have c : (V N).card < N := by
    by_contra! z
    exact (Nat.pow_lt_pow_right (by omega : 1 < N) (Nat.lt_succ_self k)).not_ge
      ((Nat.pow_le_pow_left z _).trans e)
  have y : C*size N ≤ M := Nat.mul_le_mul_left _ (Nat.succ_le_succ
    (Nat.log_mono_right (Nat.pow_le_pow_left (u.trans hj) 5)))
  exact ⟨i,d,t,jump s ns (by omega) c (m M y) r w⟩

#print axioms growth
end
end SigmaTrackGrowth
