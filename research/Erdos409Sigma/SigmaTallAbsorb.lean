import SigmaTallLevels

/-! Absorb the curve list and the bounded number of components into the saving. -/

namespace SigmaTall
noncomputable section
open Filter Finset Polynomial SigmaMoving
open SigmaSkew (Two On ByAxis)
open SigmaSlab (Grid)
open scoped Classical
variable {B N h n q a r k m j i : ℕ} {T U : Finset (ℕ × ℕ)} {P : ℚ[X]}

lemma absorb (v : 24 ≤ h) (p : 0 < N) (s : k^(16*h) ≤ N)
    (r : (3*n+1)^(16*h) ≤ N)
    (u : m ≤ k*((3*n+1)*limit h N)) : m^(16*h) ≤ N^(16*h-1) := by
  apply (Nat.pow_le_pow_left u _).trans
  rw [mul_pow,mul_pow]
  have b : limit h N^(16*h) ≤ N^((4*h-1)*4) := by
    rw [show 16*h=4*h*4 by omega,pow_mul (limit h N) (4*h) 4,pow_mul N (4*h-1) 4]
    exact Nat.pow_le_pow_left ((limit_spec (N:=N) (by omega : 0 < h)).mp le_rfl) _
  apply (Nat.mul_le_mul s (Nat.mul_le_mul r b)).trans
  rw [←pow_succ',←pow_succ']
  exact Nat.pow_le_pow_right p (by omega)

#print axioms absorb
end
end SigmaTall
