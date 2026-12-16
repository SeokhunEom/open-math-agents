import SigmaHashPivot

/-! Pass to a large affine slice while keeping every low degree hypersurface sparse. -/

namespace SigmaHash
noncomputable section
open Finset
open scoped Classical
variable {H I : Type} [Fintype H] {p : ℕ}
open SigmaPaint MvPolynomial
variable {T : Type} [Fintype I] [Fintype T] {k d : ℕ}

def residue (p : ℕ) (x : I → H → ℕ) (i : I) (j : H) : ZMod p := x i j

theorem slice [Fact p.Prime] (x : I → H → ℕ) (h : H) (hk : 0 < k)
    (V : I → T) (y : Cover x d (8*k) V) (J : Finset I)
    (a : Fintype.card I ≤ 2*J.card)
    (l : Light (residue p x) J (cost T k*p) (Fintype.card I)) :
    ∃ (w : Coeff H p) (S : Finset I),
      Fintype.card I ≤ 4*p*S.card ∧ Sparse (fun i : S => x i) d k ∧
      ∀ i ∈ S, passes h (residue p x) w i := by
  obtain ⟨w,b,u⟩ := choose (experiment h (residue p x)) (Fact.out : p.Prime).pos hk
    J (card_le_univ _) a l V
  let S := J.filter (passes h (residue p x) w)
  refine ⟨w,S,b,?_,fun _ t => (mem_filter.mp t).2⟩
  intro P hp hn
  obtain ⟨A,e,f⟩ := y P hp hn
  have g : (J.filter fun i => V i ∈ A).card ≤ (univ.filter fun i => V i ∈ A).card :=
    card_le_card (filter_subset_filter _ (subset_univ J))
  rw [Fintype.card_coe]
  refine (Nat.mul_le_mul_left k ?_).trans (u A ((Nat.mul_le_mul_left _ g).trans f))
  apply card_le_card_of_injOn (fun i : S => i.val)
  · intro i m
    exact mem_filter.mpr ⟨i.property,e i (mem_filter.mp m).2⟩
  exact Subtype.val_injective.injOn

#print axioms slice
end
end SigmaHash
