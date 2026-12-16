import SigmaCorrespondenceGraph

/-! Compatibility with two derivations extends from generators to the field they generate. -/

namespace SigmaCorrespondence
noncomputable section
open IntermediateField Polynomial Module Finset
open scoped Classical
variable {L : Type} [Field L] {F K : Subfield L}
variable {x y z x' y' z' : L} {i j k d m n : ℕ}
variable {G : Graph L} {B : IntermediateField F L} {D E : Derivation F L L} {S : Set L}

def Compatible (G : Graph L) (D E : Derivation F L L) (S : Set L) :=
  ∀ x ∈ S,∃ y,G x y ∧ G (D x) (E y)

lemma generated (a : G.Fixes F) (b : Compatible G D E S) :
    Compatible G D E (adjoin F S : Set L) := by
  intro x h
  change x ∈ adjoin F S at h
  induction h using IntermediateField.adjoin_induction with
  | mem y hy => exact b y hy
  | algebraMap y =>
    refine ⟨_,a _ y.property,?_⟩
    change G (D (algebraMap F L y)) (E (algebraMap F L y))
    rw [D.map_algebraMap,E.map_algebraMap]
    exact G.zero
  | add _ _ _ _ f g =>
    obtain ⟨x,r,s⟩ := f
    obtain ⟨y,t,u⟩ := g
    exact ⟨_,G.add r t,by rw [map_add,map_add];exact G.add s u⟩
  | mul _ _ _ _ f g =>
    obtain ⟨x,r,s⟩ := f
    obtain ⟨y,t,u⟩ := g
    refine ⟨_,G.mul r t,?_⟩
    rw [D.leibniz,E.leibniz]
    exact G.add (G.mul r u) (G.mul t s)
  | inv _ _ f =>
    obtain ⟨x,r,s⟩ := f
    refine ⟨_,G.inv r,?_⟩
    rw [D.leibniz_inv,E.leibniz_inv]
    exact G.mul (G.neg (G.pow (G.inv r) _)) s

#print axioms generated
end
end SigmaCorrespondence
