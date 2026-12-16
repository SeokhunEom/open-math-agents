import SigmaCorrespondenceContinue

/-! Consecutive blocks and their spans. -/

namespace SigmaCorrespondence
noncomputable section
open IntermediateField Polynomial Module Finset
open scoped Classical
variable {L : Type} [Field L] {F K : Subfield L}
variable {x y z x' y' z' : L} {i j k d m n : ℕ}
variable {G : Graph L} {B : IntermediateField F L} {D E : Derivation F L L} {S : Set L}
variable {P : Path F} {u v p h : ℤ} {W : Submodule F L}

def Inside (P : Path F) (W : Submodule F L) (u : ℤ) := P.A u ∈ W ∧ P.Q u ∈ W

def Interval (P : Path F) (u : ℤ) (m : ℕ) : Set L :=
  {x | ∃ i : ℤ,u ≤ i ∧ i < u+m ∧ (x=P.A i ∨ x=P.Q i)}

def hull (P : Path F) (u : ℤ) (m : ℕ) := Submodule.span F (Interval P u m)

lemma hull_mem (a : u ≤ v) (b : v < u+m) : Inside P (hull P u m) v := by
  unfold Inside hull
  exact ⟨Submodule.subset_span ⟨v,a,b,Or.inl rfl⟩,Submodule.subset_span ⟨v,a,b,Or.inr rfl⟩⟩

lemma hull_le (f : ∀ i : ℤ,u ≤ i → i < u+m → Inside P W i) : hull P u m ≤ W := by
  unfold hull
  apply Submodule.span_le.mpr
  rintro x ⟨i,a,b,h|h⟩
  · exact h.symm ▸ (f i a b).1
  exact h.symm ▸ (f i a b).2

lemma nested (P : Path F) (a : u ≤ v) (b : v+n ≤ u+m) : hull P v n ≤ hull P u m := by
  exact hull_le fun _ h k => hull_mem (a.trans h) (k.trans_le b)

#print axioms hull_mem
#print axioms hull_le
#print axioms nested
end
end SigmaCorrespondence
