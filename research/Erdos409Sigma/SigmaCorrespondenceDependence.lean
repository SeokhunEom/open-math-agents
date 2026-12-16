import SigmaCorrespondenceSeed

/-! Every sequence in a finite-dimensional space has an initial dependence of positive order. -/

namespace SigmaCorrespondence
noncomputable section
open IntermediateField Polynomial Module Finset
open scoped Classical
variable {L : Type} [Field L] {F K : Subfield L}
variable {x y z x' y' z' : L} {i j k d m n : ℕ}
variable {G : Graph L} {B : IntermediateField F L} {D E : Derivation F L L} {S : Set L}
variable {P : Path F} {u v p h : ℤ} {W : Submodule F L}

lemma dependence (K V : Type) [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (v : ℕ → V) :
    ∃ d : ℕ,∃ c : Fin (d+1) → K,v (d+1)=∑ j,c j • v j.val := by
  let S (n : ℕ) := Submodule.span K (Set.range (fun i : Fin (n+1) => v i.val))
  by_contra! h
  have a (n : ℕ) : S n < S (n+1) := by
    refine lt_of_le_not_ge (Submodule.span_mono ?_) ?_
    · rintro x ⟨i,rfl⟩
      exact ⟨i.castSucc,rfl⟩
    intro e
    have g : v (n+1) ∈ S n := e (Submodule.subset_span ⟨Fin.last (n+1),rfl⟩)
    obtain ⟨c,r⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp g
    exact h n c r.symm
  have b (n : ℕ) : n ≤ finrank K (S n) := by
    induction n with
    | zero => omega
    | succ n ih => exact Nat.succ_le_of_lt (ih.trans_lt (Submodule.finrank_lt_finrank_of_lt (a n)))
  exact Nat.not_succ_le_self (finrank K V) ((b _).trans (Submodule.finrank_le _))

#print axioms dependence
end
end SigmaCorrespondence
