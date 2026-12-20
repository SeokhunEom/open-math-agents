import SigmaControlledStable

/-! Extend a stable correspondence to a linear endomorphism of the ambient field. -/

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

def Acts (G : SigmaCorrespondence.Graph L) (W : Submodule F L) (g : L →ₗ[F] L) :=
  ∀ x ∈ W,g x ∈ W ∧ G x (g x)

lemma Stable.endomorphism (s : Stable G P W) (h : G.Fixes F) :
    ∃ g : L →ₗ[F] L,Acts G W g := by
  choose b k t using (fun x : W => s.1 x x.property)
  let f : W →ₗ[F] L := {
    toFun := b
    map_add' := fun x y => (G.eq (t (x+y)) (G.add (t x) (t y))).mp rfl
    map_smul' := fun c x => (G.eq (t (c • x)) (G.mul (h _ c.property) (t x))).mp rfl
  }
  obtain ⟨g,e⟩ := LinearMap.exists_extend f
  refine ⟨g,?_⟩
  intro x w
  let y : W := ⟨x,w⟩
  have a : g x=b y := LinearMap.congr_fun e y
  rw [a]
  exact ⟨k y,t y⟩

#print axioms Stable.endomorphism
end
end SigmaControlled
