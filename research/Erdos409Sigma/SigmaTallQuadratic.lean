import SigmaTallLevels

/-! Bound the number of integral points on a moving quadratic graph in the same height range. -/

namespace SigmaTall
noncomputable section
open Filter Finset Polynomial SigmaMoving
open SigmaSkew (Two On ByAxis)
open SigmaSlab (Grid)
open scoped Classical
variable {B N h n q a r k m j i : ℕ} {T U : Finset (ℕ × ℕ)} {P : ℚ[X]}

def Graphs (h N : ℕ) := ∀ P : ℚ[X],P.natDegree=2 →
  ∃ S : Finset ℕ,S.card ≤ limit h N ∧
    ∀ x y : ℕ,x ≤ N^2 → Matches P (x,y) → y ≤ high h N → x∈S

lemma graphs (v : 0 < h) : ∀ᶠ N in atTop,Graphs h N := by
  filter_upwards [SigmaLattice.intervals 2 2 (2*h) (by decide) (by omega),
    eventually_gt_atTop 0] with N b p
  intro P a
  obtain ⟨S,i,e⟩ := b P a 0 (high h N) (p.trans_le (high_le v p).1)
  refine ⟨S,?_,fun x y f m k => e x y f m (by omega) (by omega)⟩
  rw [limit_spec v,show 4*h=2*(2*h) by omega]
  apply i.trans
  rw [mul_comm 2 h,pow_mul (high h N)]
  apply (Nat.mul_le_mul_left N (Nat.pow_le_pow_left ((high_spec v).mp le_rfl) 2)).trans
  rw [←pow_mul,←pow_succ']
  exact Nat.pow_le_pow_right p (by omega)

def Valid (h N : ℕ) (z : ℕ × ℕ) :=
  z.1^3 ≤ N^5 ∧ z.2 ≤ high h N ∧ Two N z

lemma graph (g : Grid B N) (v : 24 ≤ h) (u : Graphs h N)
    (d : P.natDegree < 3) (b : ∀ z∈T,Valid h N z) (a : ∀ z∈T,Matches P z) :
    T.card ≤ limit h N := by
  by_cases f : P.natDegree < 2
  · have i := g.large
    exact (g.graph f (fun z j => ⟨g.small (b z j).1,(b z j).2.2⟩) a).trans
      ((Nat.pow_le_pow_right (by omega : 0<B) (by decide : 21≤23)).trans (fit g v))
  obtain ⟨S,n,k⟩ := u P (by omega)
  have e (z) (j : z∈T) : z.1∈S :=
    k _ _ (Nat.le_of_lt_succ (mem_range.mp (mem_product.mp (b z j).2.2.mem_grid).1)) (a z j) (b z j).2.1
  apply le_trans _ n
  apply card_le_card_of_injOn Prod.fst (fun x j => e x j)
  intro x j y l p
  have t : x.1=y.1 := p
  exact Prod.ext t (Nat.cast_injective (R:=ℚ) (by
    rw [←show P.eval (x.1:ℚ)=x.2 from a x j,←show P.eval (y.1:ℚ)=y.2 from a y l,t]))

#print axioms graphs
#print axioms graph
end
end SigmaTall
