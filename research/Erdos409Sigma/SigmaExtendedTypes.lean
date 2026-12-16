import SigmaExtendedExtend

/-! Finite types give two matching blocks at well-separated starting positions. -/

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

def Types (P : Route F) := ∀ m : ℕ,∃ C : Type,Finite C ∧ ∃ tag : ℤ → C,
  ∀ u v,tag u=tag v → ∃ G : SigmaCorrespondence.Graph L,G.Fixes F ∧ ∀ i : ℕ,i < m → Match G P (u+i) (v+i)

lemma Types.repeat (h : Types P) (m : ℕ) :
    ∃ n : ℕ,∀ t : ℤ,∃ u p : ℤ,t ≤ u ∧ 2 ≤ p ∧ u+p+m ≤ t+n ∧
      ∃ G : SigmaCorrespondence.Graph L,G.Fixes F ∧ ∀ i : ℕ,i < m → Match G P (u+i) (u+p+i) := by
  obtain ⟨C,inst,tag,k⟩ := h m
  let := Fintype.ofFinite C
  let b := Fintype.card C
  refine ⟨2*b+m,?_⟩
  intro t
  let s (i : Fin (b+1)) : ℤ := t+2*i.val
  obtain ⟨x,y,a,w⟩ := Fintype.exists_ne_map_eq_of_card_lt (tag ∘ s)
    (by rw [Fintype.card_fin]; exact Nat.lt_succ_self _)
  obtain ⟨i,j,d,q⟩ : ∃ i j,i < j ∧ tag (s i)=tag (s j) := by
    rcases lt_or_gt_of_ne a with l|l
    · exact ⟨x,y,l,w⟩
    exact ⟨y,x,l,w.symm⟩
  refine ⟨s i,s j-s i,by dsimp [s];omega,by dsimp [s];omega,by dsimp [s];omega,?_⟩
  rw [show s i+(s j-s i)=s j by omega]
  exact k _ _ q

#print axioms Types.repeat
end
end SigmaExtended
