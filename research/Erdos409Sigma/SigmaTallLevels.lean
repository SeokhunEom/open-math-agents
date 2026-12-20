import SigmaCleanGrowthEventual

/-! Select continuous exponents for a height below the square of the scale. -/

namespace SigmaTall
noncomputable section
open Filter Finset Polynomial SigmaMoving
open SigmaSkew (Two On ByAxis)
open SigmaSlab (Grid)
open scoped Classical
variable {B N h n q a r k m j i : ℕ} {T U : Finset (ℕ × ℕ)} {P : ℚ[X]}

def high (h N : ℕ) := Nat.nthRoot h (N^(2*h-1))

def limit (h N : ℕ) := Nat.nthRoot (4*h) (N^(4*h-1))

lemma high_spec (v : 0 < h) : a ≤ high h N ↔ a^h ≤ N^(2*h-1) :=
  (Nat.le_nthRoot_iff v.ne')

lemma limit_spec (v : 0 < h) : a ≤ limit h N ↔ a^(4*h) ≤ N^(4*h-1) :=
  Nat.le_nthRoot_iff (by omega)

lemma high_le (v : 0 < h) (b : 0 < N) : N ≤ high h N ∧ high h N ≤ N^2 := by
  refine ⟨(high_spec v).mpr (Nat.pow_le_pow_right b (by omega)),?_⟩
  apply (Nat.pow_le_pow_iff_left v.ne').mp
  rw [←pow_mul]
  exact ((high_spec v).mp le_rfl).trans (Nat.pow_le_pow_right b (by omega))

lemma fit (g : Grid B N) (v : 24 ≤ h) : B^23 ≤ limit h N := by
  have l := g.large
  rw [limit_spec (by omega)]
  apply le_trans _ (Nat.pow_le_pow_left g.bot _)
  rw [←pow_mul,←pow_mul]
  exact Nat.pow_le_pow_right (by omega) (by omega)

#print axioms high_spec
#print axioms limit_spec
#print axioms high_le
#print axioms fit
end
end SigmaTall
