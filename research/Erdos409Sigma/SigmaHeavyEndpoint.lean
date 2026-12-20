import SigmaHeavyNeighborhoods

/-! The factor window at the quintic boundary is between H^k and H^(k+16). -/

namespace SigmaHeavy
noncomputable section
open Finset Filter ArithmeticFunction SigmaVojta.Orbit
open scoped ArithmeticFunction.sigma Nat Classical
open SigmaSupercubic (gain_of_dvd step_formula)
variable {a e u v n M L H k i j b d B N : ℕ} {x : ℕ → ℕ}

theorem endpoint (k : ℕ) (p : 8≤ k) :
    ∃ T : ℕ,∀ H≥ T,∀ x : ℕ → ℕ,Chain x → ∀ b n : ℕ,
      b+H^(k+3)≤ n → x n≤ H*(H^(k+3))^5 → Many (H^k) (H^(k+16)) H x b n := by
  obtain ⟨t,w⟩ := neighborhoods ((k+3)*5+1) (Nat.succ_pos _)
  refine ⟨max 8 t,fun H h x s b n r y => ?_⟩
  have v : 3≤ H^k := (show 3≤ H by omega).trans (Nat.le_self_pow (by omega : k≠0) _)
  apply w H (by omega) (H^k) v (H^(k+16)) _ _ x s b n
    ((Nat.add_le_add_left (space (by omega) k) _).trans r)
  · rwa [pow_succ',pow_mul]
  · rw [←pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  rw [←pow_mul,←pow_add,show (k+3)*5+1=k+16+k*4 by omega]

lemma from_end {C : ℕ} (k : ℕ) (q : C*2^((k+3)*5) ≤ H) (p : 0< H)
    (r : n < (H+1)^(k+3)) (t : x n ≤ C*n^5) : x n ≤ H*(H^(k+3))^5 := by
  have l : n ≤ (2*H)^(k+3) := r.le.trans (Nat.pow_le_pow_left (by omega) _)
  apply t.trans
  apply le_trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left l 5))
  rw [mul_pow,mul_pow,←mul_assoc,←pow_mul]
  exact Nat.mul_le_mul_right _ q

#print axioms endpoint
#print axioms from_end
end
end SigmaHeavy
