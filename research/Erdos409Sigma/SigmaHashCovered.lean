import SigmaHashGain

/-! A bounded number of collision primes for every distinct pair controls the contribution of all covered incidences. -/

namespace SigmaSieveHash
noncomputable section
open Finset Filter Real
open scoped Classical
variable {k m n D : ℕ}
variable {R I : Type} [Fintype I] {K p B C M : ℕ}
variable {U : ℕ → Type} {P : Finset ℕ} {r : ∀ p,I → U p} {E t : ℕ}

def Few (r : ∀ p,I → U p) (P : Finset ℕ) (E : ℕ) : Prop :=
  ∀ i j,i ≠ j → (P.filter fun p => r p i = r p j).card ≤ E

def marks (r : ∀ p,I → U p) (P : Finset ℕ) (A : Finset I) (i : I) :=
  (P.filter fun p => Seen (r p) A i).card

omit [Fintype I] in
lemma marks_le (h : Few r P E) (A : Finset I) (i : I) : marks r P A i ≤ A.card*E := by
  let L (j) := P.filter fun p => i ≠ j ∧ r p i = r p j
  have b (j) : (L j).card ≤ E := by
    by_cases t : i = j
    · simp [L,t]
    refine (card_le_card ?_).trans (h i j t)
    intro p v
    exact mem_filter.mpr ⟨(mem_filter.mp v).1,(mem_filter.mp v).2.2⟩
  have m : (P.filter fun p => Seen (r p) A i) ⊆ A.biUnion L := by
    intro p t
    obtain ⟨a,j,y,z⟩ := mem_filter.mp t
    exact mem_biUnion.mpr ⟨j,y,mem_filter.mpr ⟨a,z⟩⟩
  refine ((card_le_card m).trans card_biUnion_le).trans ?_
  exact (sum_le_sum (fun j (_ : j ∈ A) => b j)).trans (by rw [sum_const,smul_eq_mul])

lemma swap (r : ∀ p,I → U p) (P : Finset ℕ) (A : Finset I) :
    ∑ p ∈ P, (covered (r p) A).card = ∑ i,marks r P A i := by
  simp only [covered,marks,card_eq_sum_ones,sum_filter]
  exact sum_comm

lemma budget (h : Few r P E) (A : Finset I) (a : A.card ≤ t) :
    ∑ p ∈ P,(covered (r p) A).card ≤ Fintype.card I*(t*E) := by
  rw [swap]
  refine (sum_le_sum (fun i _ => (marks_le h A i).trans (Nat.mul_le_mul_right _ a))).trans ?_
  rw [sum_const,card_univ,smul_eq_mul]

#print axioms marks_le
#print axioms swap
#print axioms budget
end
end SigmaSieveHash
