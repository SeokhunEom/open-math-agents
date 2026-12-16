import SigmaTranslatedPrimeCycle

/-! Summing the individual prime progression bounds caps the possible translation contribution at two. -/

namespace SigmaTranslatedPrime
noncomputable section
open Finset Polynomial
open scoped Classical
variable {p m k d i j : ℕ} {a q b r f g : ℚ[X]} {A Q : ℕ → ℚ[X]}

lemma Cycle.ceiling (c : Cycle p A Q) :
    ∑ i ∈ range p,(contribution (A i)+contribution (Q i)) ≤ 2 := by
  apply le_of_mul_le_mul_left _ (show 0 < (p:ℚ) by exact_mod_cast c.pos)
  rw [mul_sum]
  have t : (∑ _i ∈ range p,(2:ℚ)) = p*2 := by simp
  apply le_trans _ t.le
  apply sum_le_sum
  intro i g
  obtain ⟨a,b⟩ := c.big i (mem_range.mp g)
  rw [mul_add]
  exact (add_le_add (a.limit c.pos) (b.limit c.pos)).trans_eq (by norm_num)

#print axioms Cycle.ceiling
end
end SigmaTranslatedPrime
