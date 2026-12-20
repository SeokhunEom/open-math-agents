import SigmaTallLevels

/-! Partition a long cofactor interval into short intervals with a fixed base. -/

namespace SigmaTall
noncomputable section
open Filter Finset Polynomial SigmaMoving
open SigmaSkew (Two On ByAxis)
open SigmaSlab (Grid)
open scoped Classical
variable {B N h n q a r k m j i : ℕ} {T U : Finset (ℕ × ℕ)} {P : ℚ[X]}

lemma bins (v : 0 < h) (p : 0 < N) (w : m^(4*h) ≤ N) :
    m*(high h N/N+1) ≤ 2*limit h N := by
  let J := high h N/N
  have l : 1 ≤ J := (Nat.le_div_iff_mul_le p).mpr (by rw [one_mul];exact (high_le v p).1)
  have r : J^h ≤ N^(h-1) := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos p h)
    rw [←pow_add,show h-1+h=2*h-1 by omega,←mul_pow]
    exact (Nat.pow_le_pow_left (Nat.div_mul_le_self _ _) h).trans ((high_spec v).mp le_rfl)
  have a : m*J ≤ limit h N := by
    rw [limit_spec v,mul_pow,mul_comm 4 h,pow_mul J]
    rw [mul_comm 4 h] at w
    apply (Nat.mul_le_mul w (Nat.pow_le_pow_left r 4)).trans
    rw [←pow_mul,←pow_succ']
    exact Nat.pow_le_pow_right p (by omega)
  change m*(J+1) ≤ _
  exact (Nat.mul_le_mul_left m (by omega : J+1 ≤ J+J)).trans (by rw [mul_add];omega)

lemma axis (v : 0 < h) (p : 0 < N) (u : SigmaSkew.Fib N (4*h))
    (z : ℕ) (S : Finset ℕ) (e : ∀ i∈S,i ≤ high h N ∧ Two N (z,i)) :
    S.card≤2*limit h N := by
  have t : ∀ i∈S,i/N∈range (high h N/N+1) :=
    fun _ b => mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (e _ b).1))
  let m := Nat.nthRoot (4*h) N
  refine le_trans (card_le_mul_card_image_of_maps_to t m ?_) ?_
  · intro k _
    apply (Nat.le_nthRoot_iff (by omega : 4*h≠0)).mpr
    apply u (k*N) z
    right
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

#print axioms bins
#print axioms axis
end
end SigmaTall
