import SigmaHashAmortize

/-! If at least half the points are in heavy cells, count the new ordered collisions or charge the points already covered. -/

namespace SigmaSieveHash
noncomputable section
open Finset Filter Real
open scoped Classical
variable {k m n D : ℕ}
variable {R I : Type} [Fintype I] {K p B C M : ℕ}

def cell (r : I → R) (i : I) := univ.filter (fun j => r i = r j)

def good (r : I → R) (K p : ℕ) :=
  univ.filter fun i => K*p*(cell r i).card ≤ Fintype.card I

def Seen (r : I → R) (A : Finset I) (i : I) :=
  ∃ j ∈ A,i ≠ j ∧ r i = r j

def covered (r : I → R) (A : Finset I) := univ.filter (Seen r A)

def fresh (r : I → R) (A : Finset I) (i j : I) :=
  ¬Seen r A i ∧ i ≠ j ∧ r i = r j

def newPairs (r : I → R) (A : Finset I) :=
  ∑ i, (univ.filter (fresh r A i)).card

lemma crowd (r : I → R) (A : Finset I) (t : 2*K*p ≤ Fintype.card I)
    (h : ¬ Fintype.card I ≤ 2*(good r K p).card) :
    Fintype.card I * Fintype.card I ≤
      4*K*p*newPairs r A + 2*Fintype.card I*(covered r A).card := by
  let m := Fintype.card I
  let D := (good r K p)ᶜ
  have w : m ≤ 2*D.card := by
    rw [show D.card = _ from card_compl (good r K p)]
    unfold m
    omega
  have v (i : I) : (if i ∈ D then m else 0) ≤
      2*K*p*(univ.filter (fresh r A i)).card + (if Seen r A i then m else 0) := by
    by_cases b : i ∈ D
    · simp only [b,↓reduceIte]
      by_cases s : Seen r A i
      · simp [s]
      have y : m < K*p*(cell r i).card := by
        simpa only [D,good,mem_compl,mem_filter,mem_univ,true_and,not_le] using b
      have d : cell r i ⊆ insert i (univ.filter (fresh r A i)) := by
        intro j u
        by_cases e : i = j
        · exact mem_insert.mpr (Or.inl e.symm)
        exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _,s,e,(mem_filter.mp u).2⟩))
      have z := Nat.mul_le_mul_left (K*p) ((card_le_card d).trans (card_insert_le _ _))
      rw [mul_add,mul_one] at z
      simp only [s,↓reduceIte,add_zero]
      unfold m at *
      linarith
    simp only [b,↓reduceIte]
    exact Nat.zero_le _
  have u := sum_le_sum (s := univ) fun i _ => v i
  rw [sum_add_distrib,←sum_filter,←sum_filter,←mul_sum,filter_mem_eq_inter,
    univ_inter,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at u
  change D.card*m ≤ 2*K*p*newPairs r A + (covered r A).card*m at u
  unfold m at *
  linarith [Nat.mul_le_mul_right (Fintype.card I) w]

#print axioms crowd
end
end SigmaSieveHash
