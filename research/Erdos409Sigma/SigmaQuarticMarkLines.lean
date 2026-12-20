import SigmaQuarticMarkParameter

/-! Every moving line supports at most Y^20 admissible quartic starts. -/

namespace SigmaQuarticMark
noncomputable section
open Finset Polynomial Filter
open scoped Classical
open SigmaMoving (Matches Sizes OnCurve Cover)
open SigmaSkew (On Fits)
variable {Y N x q a b i j r k w z : ℕ} {P : ℚ[X]} {S : Finset (ℕ × ℕ)} {m c : ℚ}
variable {p y : ℕ × ℕ} {g : SigmaSkew.Frame}

theorem affine (l : Level Y) (d : P.natDegree<2)
    (h : ∀ p∈S, Case Y p) (e : ∀ p∈S,Matches P p) : S.card≤ Y^20 := by
  have t (p) (a : p∈S) : On (P.coeff 1) (P.coeff 0) p := by
    have w := e p a
    unfold Matches at w
    rw [eq_X_add_C_of_natDegree_le_one (Nat.le_of_lt_succ d),
      eval_add,eval_mul,eval_X,eval_C,eval_C] at w
    exact w.symm
  rcases S.eq_empty_or_nonempty with u|x
  · simp [u]
  obtain ⟨p,j,k⟩ := S.exists_min_image Prod.fst x
  let g : SigmaSkew.Frame := ⟨p.1,p.2,P.coeff 1⟩
  have m (z) (a : z∈S) : ∃ i,Fits g i z := SigmaSkew.param (t p j) (t z a) (k z a)
  have o : Case Y (g.Q,g.H) := h p j
  by_cases b : Y^12< g.m.den ∨ Y^12< g.m.num.natAbs
  · exact (steep o h m b).trans
      (Nat.pow_lt_pow_right (show 1< Y from lt_of_lt_of_le (by decide) l.high) (by decide))
  push Not at b
  rw [←card_image_of_injOn (f:=Prod.fst) (s:=S) (by
    intro x a y v q
    have r := e x a
    have r' := e y v
    unfold Matches at r r'
    rw [q,r'] at r
    exact Prod.ext q (Nat.cast_injective r.symm))]
  apply bound (to_line o) l (by simpa only [Int.natAbs_natCast] using b.1) b.2
  intro i hi
  obtain ⟨x,a,rfl⟩ := mem_image.mp hi
  obtain ⟨y,f⟩ := m _ a
  exact ticket f (h _ a)

lemma axis (l : Level Y) (h : ∀ p∈S, Case Y p) (e : ∀ p∈S,p.1=q) :
    S.card≤ Y^20 := by
  rw [←card_image_of_injOn (f:=Prod.snd) (s:=S) (by
    intro x a y v s
    exact Prod.ext ((e x a).trans (e y v).symm) s)]
  apply le_trans _ (le_trans (by omega :
    Y^6*(Y^6+1)≤ Y^6*(Y^6+1)+Y^6*(Y^6+1)+(2*Y^6+1)*(Y^6*(Y^6+1))) (save l))
  refine hits l (vertical_good q _) (vertical_simple q) (by unfold vertical;compute_degree!) ?_
  intro i hi
  obtain ⟨p,k,rfl⟩ := mem_image.mp hi
  rw [←e p k]
  exact (h p k).vertical_hit l

#print axioms affine
#print axioms axis
end
end SigmaQuarticMark
