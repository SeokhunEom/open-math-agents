import SigmaRepeatProgram

/-! The order can be chosen no larger than the dimension plus one. -/

namespace SigmaStride
noncomputable section
open Finset Module Polynomial
open scoped Classical
open SigmaRecurrence
open SigmaTranslatedPrime (state phi Large Cycle)
open SigmaProbes (form combine compose)
open SigmaForecast (Duo Vec readAt)
open SigmaRepeat (applyRows Pattern)
variable {d p m n k r i j h L B : ℕ} {I : Type}
variable {a q : ℕ → ℕ} {c : Fin (d+1) → ℚ}
variable {f : ℕ → Duo I} {C : I → Vec I} {z : Vec I}

lemma dependence (V : Type) [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] (v : ℕ → V) :
    ∃ d ∈ range (finrank ℚ V+1),∃ c : Fin (d+1) → ℚ,
      v (d+1)=∑ j,c j • v j.val := by
  let S (n : ℕ) := Submodule.span ℚ (Set.range (fun i : Fin (n+1) => v i.val))
  by_contra! h
  have a (n : ℕ) (t : n < finrank ℚ V+1) : S n < S (n+1) := by
    refine lt_of_le_not_ge (Submodule.span_mono ?_) ?_
    · rintro x ⟨i,rfl⟩
      exact ⟨i.castSucc,rfl⟩
    intro e
    have g : v (n+1) ∈ S n := e (Submodule.subset_span ⟨Fin.last (n+1),rfl⟩)
    obtain ⟨c,r⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp g
    exact h n (mem_range.mpr t) c r.symm
  have b (n : ℕ) (t : n ≤ finrank ℚ V+1) : n ≤ finrank ℚ (S n) := by
    induction n with
    | zero => omega
    | succ n ih =>
      exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt
        (Submodule.finrank_lt_finrank_of_lt (a n t)))
  exact Nat.not_succ_le_self (finrank ℚ V) ((b _ le_rfl).trans (Submodule.finrank_le _))

#print axioms dependence
end
end SigmaStride
