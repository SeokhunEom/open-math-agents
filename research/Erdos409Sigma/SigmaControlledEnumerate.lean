import SigmaControlledStable

/-! The two coordinates of a bounded interval form a fixed finite generating family. -/

namespace SigmaControlled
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

def list (P : Route F) (u : ℤ) (n : ℕ) (i : Fin n × Bool) : L :=
  if i.2 then P.A (u+i.1.val) else P.Q (u+i.1.val)

lemma range (P : Route F) (u : ℤ) (n : ℕ) : Set.range (list P u n)=Interval P u n := by
  ext x
  constructor
  · rintro ⟨⟨i,b⟩,rfl⟩
    refine ⟨u+i.val,by omega,by omega,?_⟩
    cases b
    · exact Or.inr rfl
    exact Or.inl rfl
  rintro ⟨i,a,b,e⟩
  let j : Fin n := ⟨(i-u).toNat,by omega⟩
  have h : u+j.val=i := by dsimp [j];omega
  rcases e with rfl|rfl
  · exact ⟨(j,true),congrArg P.A h⟩
  exact ⟨(j,false),congrArg P.Q h⟩

lemma samples (P : Route F) (u : ℤ) (n : ℕ) (j : Fin n × Bool) :
    list P u n j ∈ Interval P u n := by
  rw [← range]
  exact ⟨j,rfl⟩

#print axioms range
#print axioms samples
end
end SigmaControlled
