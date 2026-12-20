import SigmaQuarticMarkVertical

/-! An integral parameter on a line bounds the number of inputs when either slope coordinate is large. -/

namespace SigmaQuarticMark
noncomputable section
open Finset Polynomial Filter
open scoped Classical
open SigmaMoving (Matches Sizes OnCurve Cover)
open SigmaSkew (On Fits)
variable {Y N x q a b i j r k w z : ℕ} {P : ℚ[X]} {S : Finset (ℕ × ℕ)} {m c : ℚ}
variable {p y : ℕ × ℕ} {g : SigmaSkew.Frame}

lemma to_line (a : Case Y (g.Q,g.H)) : Line g.H g.Q g.m.den g.m.num := by
  refine ⟨by exact_mod_cast a.top,by exact_mod_cast a.base,?_,by exact_mod_cast a.odd,
    by exact_mod_cast g.m.den_pos,(Rat.isCoprime_num_den _).symm⟩
  exact_mod_cast a.other

lemma ticket (f : Fits g i p) (a : Case Y p) :
    Ticket Y g.m.den (row g.H g.Q g.m.den g.m.num) p.1 := by
  have v : (g.m.den : ℤ) * (g.H + 1 : ℤ)+g.m.num*((p.1:ℤ)-g.Q) =
      (g.m.den:ℤ)*((p.2:ℤ)+1) := by
    rw [f.1,f.2,Nat.cast_add,Nat.cast_mul]
    ring
  obtain ⟨b,r,j,t,h,k,e,y⟩ := a.marked
  refine ⟨a.base,a.short,b,r,j,t,h,k,?_,y⟩
  have z : (b:ℤ)*r^2+1=(p.2+1:ℤ)*(p.1^4+p.1^3+p.1^2+p.1+1) := by exact_mod_cast e
  simp only [row,geo,eval_sub,eval_mul,eval_add,eval_C,eval_X,eval_one,eval_pow,v]
  linear_combination (g.m.den:ℤ)*z

lemma steep (a : Case Y (g.Q,g.H)) (h : ∀ p∈S, Case Y p)
    (t : ∀ p∈S,∃ i : ℕ,Fits g i p)
    (w : Y^12< g.m.den ∨ Y^12< g.m.num.natAbs) : S.card≤ Y^18+1 := by
  have o : 0 < Y^12 := by
    have r : 0< Y^30 := a.base.trans_le a.short
    exact pow_pos (Nat.pos_of_ne_zero (by intro y;subst Y;norm_num at r)) _
  choose! k f using t
  have m : S.image k⊆range (Y^18+1) := by
    intro i hi
    obtain ⟨p,y,rfl⟩ := mem_image.mp hi
    rw [mem_range,Nat.lt_succ_iff]
    apply Nat.le_of_mul_le_mul_left _ o
    rw [←pow_add,show 12+18=30 by decide]
    obtain ⟨d,e⟩ := (f p y).slope
    have r := h p y
    rcases w with u|u
    · apply (Nat.mul_le_mul_right _ u.le).trans
      rw [←d]
      have x : g.Q≤ Y^30 := a.short
      have z := r.short
      omega
    apply (Nat.mul_le_mul_right _ u.le).trans
    rw [←e]
    have l : g.H≤ Y^30 := a.small
    have z := r.small
    omega
  rw [←card_image_of_injOn (f:=k) (s:=S) (by
    intro p i q j b
    exact (f p i).unique (b.symm ▸ f q j))]
  exact (card_le_card m).trans_eq (card_range _)

#print axioms to_line
#print axioms ticket
#print axioms steep
end
end SigmaQuarticMark
