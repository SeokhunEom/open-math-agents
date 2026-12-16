import SigmaHashCrowd

/-! Adding one sample covers exactly the previously unseen collisions with that point. -/

namespace SigmaSieveHash
noncomputable section
open Finset Filter Real
open scoped Classical
variable {k m n D : ℕ}
variable {R I : Type} [Fintype I] {K p B C M : ℕ}

def gain (r : I → R) (A : Finset I) (j : I) :=
  (univ.filter fun i => fresh r A i j).card

lemma change (r : I → R) (A : Finset I) (j : I) :
    (covered r (insert j A)).card = (covered r A).card + gain r A j := by
  have d : Disjoint (covered r A) (univ.filter fun i => fresh r A i j) := by
    rw [disjoint_left]
    exact fun _ t u => (mem_filter.mp u).2.1 (mem_filter.mp t).2
  rw [gain,←card_union_of_disjoint d]
  congr 1
  ext i
  simp only [covered,mem_filter,mem_univ,true_and,mem_union,fresh,Seen,mem_insert]
  grind

lemma total (r : I → R) (A : Finset I) : newPairs r A = ∑ j,gain r A j := by
  simp only [newPairs,gain,card_eq_sum_ones,sum_filter]
  exact sum_comm

lemma more [Nonempty I] {P : Finset ℕ} {U : ℕ → Type} (r : ∀ p,I → U p)
    (A : Finset I) (W : ℕ)
    (h : Fintype.card I * Fintype.card I ≤ W*∑ p ∈ P,newPairs (r p) A) :
    ∃ j, Fintype.card I ≤ W*∑ p ∈ P,gain (r p) A j := by
  have e : ∑ _j : I, Fintype.card I ≤ ∑ j, W*∑ p ∈ P,gain (r p) A j := by
    rw [sum_const,card_univ,smul_eq_mul,←mul_sum,sum_comm]
    simpa only [total] using h
  obtain ⟨j,_,l⟩ := exists_le_of_sum_le univ_nonempty e
  exact ⟨j,l⟩

#print axioms change
#print axioms total
#print axioms more
end
end SigmaSieveHash
