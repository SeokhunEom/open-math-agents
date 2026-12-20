import SigmaTallFlipAxis
import SigmaTallFlipAffine

/-! Bound all contributions when the square base is the taller coordinate. -/

namespace SigmaTallFlip
noncomputable section
open Filter Finset Polynomial SigmaMoving
open SigmaSkew (Two On ByAxis)
open SigmaSlab (Grid)
open scoped Classical
variable {B N h n q a r k m j i : ℕ} {T U : Finset (ℕ × ℕ)} {P : ℚ[X]}
open SigmaTall (limit limit_spec high high_spec high_le bins fit Graphs graphs absorb)

lemma graph (g : Grid B N) (v : 24 ≤ h) (u : Graphs h N)
    (d : P.natDegree < 3) (b : ∀ z∈T,Valid h N z) (a : ∀ z∈T,Matches P z) :
    T.card ≤ limit h N := by
  by_cases f : P.natDegree < 2
  · have i := g.large
    exact (affine g f b a).trans
      ((Nat.pow_le_pow_right (by omega : 0<B) (by decide : 21≤23)).trans (fit g v))
  obtain ⟨S,n,k⟩ := u P (by omega)
  have e (z) (j : z∈T) : z.1∈S :=
    k _ _ (Nat.le_of_lt_succ (mem_range.mp (mem_product.mp (grid v (b z j) g.pos)).1)) (a z j) (b z j).2.1
  apply le_trans _ n
  apply card_le_card_of_injOn Prod.fst (fun x j => e x j)
  intro x j y l p
  have t : x.1=y.1 := p
  exact Prod.ext t (Nat.cast_injective (R:=ℚ) (by
    rw [←show P.eval (x.1:ℚ)=x.2 from a x j,←show P.eval (y.1:ℚ)=y.2 from a y l,t]))

lemma aggregate (g : Grid B N) (v : 24 ≤ h) (u : Graphs h N) (r : SigmaSkew.Fib N (4*h))
    (b : ∀ z∈T,Valid h N z) (c : Cover n 3 B T) :
    T.card ≤ (3*n+1)*limit h N := by
  obtain ⟨V,F,S,d,e,w,s,t⟩ := c
  have k : T.card ≤ V.card*(2*limit h N)+F.card*limit h N+B^23 := by
    apply SigmaSlab.split_bound (Covered V F) (·∈S) t
    · intro U l m
      apply SigmaSlab.split_bound (fun z => z.1∈V) (fun z => ∃ P∈F,Matches P z) m
      · intro W a f
        apply SigmaArc.cover_count W V (fun z j => z.1=j) _ (fun z y => ⟨_,f z y,rfl⟩)
        intro j _ D i o
        rw [←card_image_of_injOn (f:=Prod.snd) (s:=D) (by
          intro x y z t p
          exact Prod.ext ((o x y).trans (o z t).symm) p)]
        apply axis (by omega) g.pos r j
        intro y t
        obtain ⟨z,p,rfl⟩ := mem_image.mp t
        rw [←o z p]
        exact (b z (l (a (i p)))).2
      intro W a f
      apply SigmaArc.cover_count W F (fun z P => Matches P z) _ f
      exact fun P y D i => graph g v u (w P y) (fun z j => b _ (l (a (i j))))
    exact fun U _ m => (card_le_card (show U⊆S from fun _ => m _)).trans s
  apply k.trans
  exact (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ d)
    (Nat.mul_le_mul_right _ e)) (fit g v)).trans_eq (by ring)

#print axioms graph
#print axioms aggregate
end
end SigmaTallFlip
