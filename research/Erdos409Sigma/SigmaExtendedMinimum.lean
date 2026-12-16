import SigmaExtendedStable

/-! Select an interval length above which the minimum rank is attained. -/

namespace SigmaExtended
noncomputable section
open IntermediateField Polynomial Module Finset
open scoped Classical
variable {L : Type} [Field L] {F K : Subfield L}
variable {x y z x' y' z' : L} {i j k d m n : ℕ}
variable {G : SigmaCorrespondence.Graph L} {B : IntermediateField F L} {D E : Derivation F L L} {S : Set L}
variable {a q r b c t w u v a' q' r' b' c' t' w' : L}
open SigmaCorrespondence (Axes phi flow compare_flow Separates Step generated Compatible implicit_value)
open OAI.NumberTheory.Transcendence.FieldDerivation
variable {s s' : L}
variable {P : Route F} {u v p h : ℤ} {W : Submodule F L}

def Frequent (P : Route F) (d : ℕ) :=
  ∀ m : ℕ,∃ u : ℤ,u+m ≤ 0 ∧ ∃ W : Submodule F L,
    FiniteDimensional F W ∧ finrank F W ≤ d ∧ hull P u m ≤ W

lemma minimum (h : ∃ d,Frequent P d) :
    ∃ d m : ℕ,Frequent P d ∧ 2 ≤ m ∧ ∀ v : ℤ,v+m ≤ 0 → d ≤ finrank F (hull P v m) := by
  let d := Nat.find h
  have t := Nat.find_spec h
  by_contra! b
  have q : ∀ m : ℕ,2 ≤ m → ∃ v : ℤ,v+m ≤ 0 ∧ finrank F (hull P v m) < d :=
    fun m s => b d m t s
  obtain ⟨_,_,a⟩ := q 2 le_rfl
  apply Nat.find_min h (show d-1 < d by omega)
  intro m
  obtain ⟨v,c,r⟩ := q (m+2) (by omega)
  have g : (Interval P v (m+2)).Finite := by
    have i := Set.finite_Ico v (v+((m+2 : ℕ) : ℤ))
    apply ((i.image P.A).union (i.image P.Q)).subset
    rintro x ⟨j,l,u,t|t⟩
    · exact Or.inl ⟨j,⟨l,u⟩,t.symm⟩
    exact Or.inr ⟨j,⟨l,u⟩,t.symm⟩
  exact ⟨v,by omega,hull P v (m+2),FiniteDimensional.span_of_finite F g,by omega,
    nested P le_rfl (by omega)⟩

#print axioms minimum
end
end SigmaExtended
