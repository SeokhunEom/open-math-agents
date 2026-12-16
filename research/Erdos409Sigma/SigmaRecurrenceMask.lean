import SigmaRecurrenceAnnihilator

/-! The difference of two unequal subset polynomials can be oriented to make a monic relation with coefficients zero or signed units. -/

namespace SigmaRecurrence
noncomputable section
open Finset Polynomial Module
open scoped Classical NNReal
variable {d p m n k r : ℕ} {z : ℂ} {f g : ℚ[X]} {P : ℤ[X]}
variable {V : Type} [AddCommGroup V] [Module ℚ V] {T : Module.End ℚ V} {v : V}

def mask (S : Finset ℕ) : ℤ[X] := ∑ i ∈ S,X^i

lemma read_mask (S : Finset ℕ) (i : ℕ) :
    (mask S).coeff i = if i∈S then 1 else 0 := by
  rw [mask,finsetSum_coeff]
  simp [coeff_X_pow]

lemma short_or_neg {P : ℤ[X]} (v : P≠0) (s : ∀ i : ℕ,|P.coeff i| ≤ 1) :
    Short P ∨ Short (-P) := by
  have h : |P.leadingCoeff| ≤ 1 := s _
  have t := leadingCoeff_ne_zero.mpr v
  rw [abs_le] at h
  by_cases k : P.leadingCoeff=1
  · exact Or.inl ⟨k,s⟩
  refine Or.inr ⟨?_,fun i => ?_⟩
  · rw [Monic,leadingCoeff_neg]
    omega
  rw [coeff_neg,abs_neg]
  exact s i

lemma choose_sign {S R : Finset ℕ} (t : S≠R) :
    Short (mask S-mask R) ∨ Short (-(mask S-mask R)) := by
  apply short_or_neg
  · intro e
    apply t
    ext i
    have m := congrArg (fun p : ℤ[X] => p.coeff i) (sub_eq_zero.mp e)
    simp only [read_mask] at m
    split_ifs at m <;> tauto
  intro i
  rw [coeff_sub,read_mask,read_mask]
  split_ifs <;> norm_num

#print axioms read_mask
#print axioms short_or_neg
#print axioms choose_sign
end
end SigmaRecurrence
