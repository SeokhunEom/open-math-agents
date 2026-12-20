import SigmaJetsSystem

/-! A shortest system of coefficient equations by nullity. -/

namespace SigmaJets
noncomputable section
open Filter Finset Module OAI.NumberTheory.Transcendence.Fields
open scoped Classical
variable {L : Type} [Field L] [CharZero L] {K : Subfield L} {I : Type} [Fintype I]
variable {z : I → L} {x y : L} {n m : ℕ}

variable (F : System K) (w : I → L)
def System.nulls (n : ℕ) : Submodule L (I → L) where
  carrier := {a | ∀ k≤n,∑ i,a i * F.eval k (w i) = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b h g k hk
    simp only [Pi.add_apply,add_mul,sum_add_distrib,h k hk,g k hk,zero_add]
  smul_mem' := by
    intro x a h k hk
    simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,←mul_sum,h k hk,mul_zero]

lemma optimal (K : Subfield L) :
    ∃ F : System K,∃ n,∀ G : System K,∀ m,
      G.nulls w m ≤ F.nulls w n → G.nulls w m=F.nulls w n := by
  have h : ∃ k : ℕ,∃ F : System K,∃ n,finrank L (F.nulls w n)=k :=
    ⟨_,flow (0 : Derivation K L L),0,rfl⟩
  obtain ⟨F,n,hF⟩ := Nat.find_spec h
  refine ⟨F,n,fun G m p => Submodule.eq_of_le_of_finrank_le p ?_⟩
  rw [hF]
  exact Nat.find_min' h ⟨G,m,rfl⟩

#print axioms optimal
end
end SigmaJets
