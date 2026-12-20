import SigmaTallAvoid

/-! Partition a long base interval into short intervals with a fixed cofactor. -/

namespace SigmaTallFlip
open SigmaTall (limit limit_spec high high_spec high_le bins fit Graphs graphs absorb)
noncomputable section
open Filter Finset Polynomial SigmaMoving
open SigmaSkew (Two On ByAxis)
open SigmaSlab (Grid)
open scoped Classical
variable {B N h n q a r k m j i : ℕ} {T U : Finset (ℕ × ℕ)} {P : ℚ[X]}

lemma axis (v : 0 < h) (p : 0 < N) (u : SigmaSkew.Fib N (4*h))
    (z : ℕ) (S : Finset ℕ) (e : ∀ i∈S,i ≤ high h N ∧ Two N (i,z)) :
    S.card≤2*limit h N := by
  have t : ∀ i∈S,i/N∈range (high h N/N+1) :=
    fun _ b => mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (e _ b).1))
  let m := Nat.nthRoot (4*h) N
  refine le_trans (card_le_mul_card_image_of_maps_to t m ?_) ?_
  · intro k _
    apply (Nat.le_nthRoot_iff (by omega : 4*h≠0)).mpr
    apply u (k*N) z
    left
    intro i x
    obtain ⟨y,j⟩ := mem_filter.mp x
    have g : i/N=k := j
    rw [←g]
    have v := Nat.mod_add_div i N
    rw [mul_comm] at v
    have q := Nat.mod_lt i p
    exact ⟨Nat.div_mul_le_self i N,by omega,(e i y).2.edge⟩
  rw [card_range]
  exact bins v p ((Nat.le_nthRoot_iff (by omega : 4*h≠0)).mp le_rfl)

#print axioms axis
end
end SigmaTallFlip
