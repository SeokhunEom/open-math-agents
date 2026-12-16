import SigmaCorrespondenceFirst

/-! Linear recurrences on two-sided words and continuation across the first failure. -/

namespace SigmaCorrespondence
noncomputable section
open IntermediateField Polynomial Module Finset
open scoped Classical
variable {L : Type} [Field L] {F K : Subfield L}
variable {x y z x' y' z' : L} {i j k d m n : ℕ}
variable {G : Graph L} {B : IntermediateField F L} {D E : Derivation F L L} {S : Set L}
variable {P : Path F} {u v p h : ℤ} {W : Submodule F L}

def Structured (P : Path F) := (∃ d,Frequent P d) ∧ Types P

theorem Structured.forward [CharZero L] (h : Structured P) :
    ∃ d : ℕ,∃ c : Fin (d+1) → F,∀ i : ℕ,Both c P i := by
  obtain ⟨_,n,s,W,inst,a⟩ := shift h.1 h.2
  obtain ⟨d,c,g⟩ := first P n a
  refine ⟨d,c,?_⟩
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases b : i < n
    · exact g i b
    have t := s.1
    have k := s.advance (by omega) (ih (i-n) (by omega))
    rwa [show ((i-n : ℕ) : ℤ)+n=i by omega] at k

theorem Structured.extend [CharZero L] (h : Structured P) {c : Fin (d+1) → F}
    (a : ∀ i : ℤ,i < 0 → Both c P i) : Both c P 0 := by
  obtain ⟨_,n,s,_⟩ := shift h.1 h.2
  have b := s.1
  simpa using s.advance le_rfl (a (-(n:ℤ)) (by omega))

#print axioms Structured.forward
#print axioms Structured.extend
end
end SigmaCorrespondence
