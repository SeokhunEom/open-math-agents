import SigmaHeavyEndpoint

/-! Extract the balanced blocks from any sufficiently late value below a fixed multiple of the fifth power. -/

namespace SigmaHeavy
noncomputable section
open Finset Filter ArithmeticFunction SigmaVojta.Orbit
open scoped ArithmeticFunction.sigma Nat Classical
open SigmaSupercubic (gain_of_dvd step_formula)
variable {a e u v n M L H k i j b d B N : ℕ} {x : ℕ → ℕ}

def radius (k n : ℕ) := Nat.nthRoot (k+3) n

theorem quintic (C k : ℕ) (p : 8≤ k) :
    ∃ N : ℕ,∀ n≥ N,∀ x : ℕ → ℕ,Chain x → x n ≤ C*n^5 →
      let H := radius k n
      Many (H^k) (H^(k+16)) H x (n-H^(k+3)) n := by
  obtain ⟨T,t⟩ := endpoint k p
  let K := max (max 1 T) (C*2^((k+3)*5))
  refine ⟨K^(k+3),fun n z x s w => ?_⟩
  let H := radius k n
  have h : K≤ H := (Nat.le_nthRoot_iff (by omega : k+3≠0)).mpr z
  have b : H^(k+3)≤ n := Nat.pow_nthRoot_le (.inl (by omega : k+3≠0))
  have u : n < (H+1)^(k+3) :=
    lt_of_not_ge fun e => Nat.not_succ_le_self H ((Nat.le_nthRoot_iff (by omega : k+3≠0)).mpr e)
  unfold K at h
  exact t H (by omega) x s _ _ (Nat.sub_add_cancel b).le
    (from_end k (by omega) (by omega) u w)

#print axioms quintic
end
end SigmaHeavy
