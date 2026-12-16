import SigmaHashChoose

/-! An affine equation with a prescribed unit coefficient takes each intercept exactly once. -/

namespace SigmaHash
noncomputable section
open Finset
open scoped Classical
variable {H I : Type} [Fintype H] {p : ℕ}

abbrev Coeff (H : Type) (p : ℕ) := (H → ZMod p) × ZMod p

def mask (h : H) (x : H → ZMod p) (j : H) := if j = h then 0 else x j

def affine (h : H) (x : H → ZMod p) (f : H → ZMod p) :=
  x h + ∑ j,f j * mask h x j

def passes (h : H) (x : I → H → ZMod p) (w : Coeff H p) (i : I) :=
  w.2 = affine h (x i) w.1

lemma first [NeZero p] (h : H) (x : I → H → ZMod p) (i : I) :
    p*(univ.filter fun w => passes h x w i).card = Fintype.card (Coeff H p) := by
  let e : {w : Coeff H p // passes h x w i} ≃ (H → ZMod p) :=
    { toFun := fun w => w.val.1
      invFun := fun f => ⟨(f,affine h (x i) f),rfl⟩
      left_inv := fun w => Subtype.ext (Prod.ext rfl w.property.symm)
      right_inv := fun _ => rfl }
  rw [←Fintype.card_subtype,Fintype.card_congr e,Fintype.card_prod,ZMod.card,mul_comm]

lemma pivot (h : H) (x y : H → ZMod p) (n : x ≠ y)
    (f : H → ZMod p) (u : affine h x f = affine h y f) :
    ∃ j, mask h x j ≠ mask h y j := by
  by_contra! a
  unfold affine at u
  simp only [a,add_left_inj] at u
  apply n
  funext j
  by_cases t : j = h
  · exact t.symm ▸ u
  simpa only [mask,t,↓reduceIte] using a j

#print axioms first
#print axioms pivot
end
end SigmaHash
