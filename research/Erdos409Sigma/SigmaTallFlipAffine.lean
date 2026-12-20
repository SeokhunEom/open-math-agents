import SigmaTallAvoid

/-! Swap the coordinates in each affine graph and in the determinant box. -/

namespace SigmaTallFlip
noncomputable section
open Filter Finset Polynomial SigmaMoving
open SigmaSkew (Two On ByAxis)
open SigmaSlab (Grid)
open scoped Classical
variable {B N h n q a r k m j i : ℕ} {T U : Finset (ℕ × ℕ)} {P : ℚ[X]}
open SigmaTall (limit limit_spec high high_spec high_le bins fit Graphs graphs absorb)

def Valid (h N : ℕ) (z : ℕ × ℕ) :=
  z.1^3 ≤ N^5 ∧ z.2 ≤ high h N ∧ Two N z.swap

lemma grid (s : 24 ≤ h) {z : ℕ × ℕ} (t : Valid h N z) (p : 0 < N) :
    z∈range (N^2+1) ×ˢ range (N^3+1) := by
  have a : z.1 ≤ N^2 := by
    apply (Nat.pow_le_pow_iff_left (by decide : 3≠0)).mp
    rw [←pow_mul]
    exact t.1.trans (Nat.pow_le_pow_right p (by decide))
  have b := (high_le (by omega : 0 < h) p).2
  exact mem_product.mpr ⟨mem_range.mpr (by omega),
    mem_range.mpr (Nat.lt_succ_of_le (t.2.1.trans (b.trans (Nat.pow_le_pow_right p (by decide)))))⟩

lemma affine (g : Grid B N) (d : P.natDegree < 2) (b : ∀ z∈T,Valid h N z)
    (a : ∀ z∈T,Matches P z) : T.card ≤ B^21 := by
  have u (x) (i : x∈T) : (x.2:ℚ) = P.coeff 1*x.1+P.coeff 0 := by
    have e := a x i
    unfold Matches at e
    rw [eq_X_add_C_of_natDegree_le_one (Nat.le_of_lt_succ d),
      eval_add,eval_mul,eval_X,eval_C,eval_C] at e
    exact e.symm
  rw [←card_image_of_injective T Prod.swap_injective]
  by_cases q : P.coeff 1=0
  · rcases T.eq_empty_or_nonempty with t|⟨y,k⟩
    · simp [t]
    apply le_trans _ (Nat.pow_le_pow_right (by have := g.large;omega : 0 < B) (by decide : 20≤21))
    apply g.vertical y.2
    · intro z j
      obtain ⟨x,i,rfl⟩ := mem_image.mp j
      exact ⟨g.small (b _ i).1,(b _ i).2.2⟩
    intro z j
    obtain ⟨x,i,rfl⟩ := mem_image.mp j
    have e : (x.2:ℚ) = y.2 := by rw [u x i,u y k,q,zero_mul,zero_mul]
    exact Nat.cast_injective (R:=ℚ) e
  apply g.oblique (z:=-(P.coeff 0)/P.coeff 1) (inv_ne_zero q)
  intro z j
  obtain ⟨x,i,rfl⟩ := mem_image.mp j
  refine ⟨?_,(b _ i).2.2⟩
  change (x.1:ℚ)=(P.coeff 1)⁻¹*x.2+ -(P.coeff 0)/P.coeff 1
  rw [u x i]
  field_simp
  ring

#print axioms grid
#print axioms affine
end
end SigmaTallFlip
