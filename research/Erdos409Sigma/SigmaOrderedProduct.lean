import SigmaOrderedSpecialize

/-! A fixed nonzero equation on a Cartesian power forces one bounded-degree equation on the entire factor set. -/

namespace SigmaProduct
noncomputable section
open Finset MvPolynomial
open scoped Classical
variable {I H J : Type}

theorem restrict [Fintype I] (P : MvPolynomial (I × H) ℚ) (np : P ≠ 0) :
    ∃ d : ℕ, ∀ S : Set (H → ℚ),
      (∀ x : I × H → ℚ,(∀ i,(fun j => x (i,j)) ∈ S) → eval x P = 0) →
      ∃ f : MvPolynomial H ℚ,f ≠ 0 ∧ f.totalDegree ≤ d ∧ ∀ x ∈ S,eval x f = 0 := by
  obtain ⟨d,w⟩ := limit H P
  refine ⟨d,?_⟩
  intro S h
  by_contra! e
  have g (T : Finset I) : ∃ p : I × H → ℚ,eval p P ≠ 0 ∧ ∀ i ∈ T,(fun j => p (i,j)) ∈ S := by
    induction T using Finset.induction_on with
    | empty =>
      have b : ∃ p,eval p P ≠ 0 := by
        by_contra! z
        apply np
        apply MvPolynomial.funext
        intro p
        rw [z,map_zero]
      obtain ⟨p,t⟩ := b
      exact ⟨p,t,by simp⟩
    | @insert i T hi ih =>
      obtain ⟨p,n,b⟩ := ih
      have a : aeval (oneRow p i) P ≠ 0 := by
        intro z
        apply n
        rw [←restore p i,←eval_row,z,map_zero]
      obtain ⟨x,hx,v⟩ := e _ a (w _ (oneRow_degree p i))
      rw [eval_row] at v
      refine ⟨changeRow p i x,v,?_⟩
      intro j l
      rcases mem_insert.mp l with rfl|r
      · simpa only [changeRow,↓reduceIte] using hx
      have z : j ≠ i := fun e => hi (e ▸ r)
      simpa only [changeRow,z,↓reduceIte] using b j r
  obtain ⟨p,n,b⟩ := g univ
  exact n (h p (fun i => b i (mem_univ i)))

#print axioms restrict
end
end SigmaProduct
