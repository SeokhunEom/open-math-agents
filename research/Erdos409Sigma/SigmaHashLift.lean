import SigmaHashSlice

/-! Choose bounded nonnegative integer representatives with distinguished coefficient equal to one. -/

namespace SigmaHash
noncomputable section
open Finset
open scoped Classical
variable {H I : Type} [Fintype H] {p : ℕ}

def Eqn (p : ℕ) (h : H) (x : I → H → ℕ) : Prop :=
  ∃ (b : ℕ) (c : H → ℕ), b < p ∧ c h = 1 ∧ (∀ j, c j < p) ∧
    ∀ i, p ∣ b + ∑ j,c j * x i j

lemma equation [Fact p.Prime] (x : I → H → ℕ) (h : H) (w : Coeff H p)
    (u : ∀ i, passes h (residue p x) w i) : Eqn p h x := by
  let c : H → ℕ := fun j => if j = h then 1 else (w.1 j).val
  refine ⟨(-w.2).val,c,ZMod.val_lt _,by simp [c],?_,?_⟩
  · intro j
    unfold c
    split
    · exact (Fact.out : p.Prime).one_lt
    exact ZMod.val_lt _
  intro i
  have a (j) : (c j : ZMod p)*(x i j : ZMod p) =
      (if j = h then residue p x i h else 0) + w.1 j * mask h (residue p x i) j := by
    by_cases t : j = h <;> simp [mask,c,residue,t]
  rw [← ZMod.natCast_eq_zero_iff]
  simp only [Nat.cast_add,Nat.cast_sum,Nat.cast_mul,ZMod.natCast_zmod_val,a,
    sum_add_distrib,sum_ite_eq',mem_univ,↓reduceIte]
  exact neg_add_eq_zero.mpr (u i)

#print axioms equation
end
end SigmaHash
