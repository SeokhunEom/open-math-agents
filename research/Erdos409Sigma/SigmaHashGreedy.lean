import SigmaHashCovered

/-! A deterministic greedy choice of sample points produces many distinct collision primes across the family. -/

namespace SigmaSieveHash
noncomputable section
open Finset Filter Real
open scoped Classical
variable {k m n D : ℕ}
variable {R I : Type} [Fintype I] {K p B C M : ℕ}
variable {U : ℕ → Type} {P : Finset ℕ} {r : ∀ p,I → U p} {E t : ℕ}

lemma greedy [Nonempty I] (h : Few r P E) (hb : 0 < B)
    (c : 1 ≤ (C:ℝ)*∑ p ∈ P, (p:ℝ)⁻¹)
    (b : ∀ p ∈ P, B ≤ p ∧ 2*K*p ≤ Fintype.card I)
    (v : ∀ p ∈ P, ¬ Fintype.card I ≤ 2*(good (r p) K p).card)
    (a : 4*C*(t*E) ≤ B) :
    ∃ A : Finset I,A.card ≤ t ∧
      t*Fintype.card I ≤ 8*C*K*∑ i,marks r P A i := by
  induction t with
  | zero => exact ⟨∅,by simp,by simp⟩
  | succ t ih =>
    have y := (Nat.mul_le_mul_left (4*C) (Nat.mul_le_mul_right E
      (Nat.le_succ t))).trans a
    obtain ⟨A,w,u⟩ := ih y
    have m : 4*C*(∑ p ∈ P,(covered (r p) A).card) ≤ Fintype.card I * B := by
      refine (Nat.mul_le_mul_left _ (budget h A w)).trans ?_
      rw [mul_left_comm]
      exact Nat.mul_le_mul_left _ y
    have g := amortize hb c (g := fun p => newPairs (r p) A)
      (fun p hp => ⟨(b p hp).1,crowd (r p) A (b p hp).2 (v p hp)⟩) m
    obtain ⟨j,l⟩ := more r A _ g
    refine ⟨insert j A,(card_insert_le _ _).trans (Nat.succ_le_succ w),?_⟩
    rw [←swap] at u ⊢
    rw [Nat.succ_mul t]
    simp only [change,sum_add_distrib,mul_add]
    exact Nat.add_le_add u l

#print axioms greedy
end
end SigmaSieveHash
