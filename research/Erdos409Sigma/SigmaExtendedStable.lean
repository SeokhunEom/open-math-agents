import SigmaExtendedReady

/-! Finite matched intervals of maximal rank give invariant spans in the common ring. -/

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

def Inside (P : Route F) (W : Submodule F L) (u : ℤ) := P.A u ∈ W ∧ P.Q u ∈ W

def Interval (P : Route F) (u : ℤ) (m : ℕ) : Set L :=
  {x | ∃ i : ℤ,u ≤ i ∧ i < u+m ∧ (x=P.A i ∨ x=P.Q i)}

def hull (P : Route F) (u : ℤ) (m : ℕ) := Submodule.span F (Interval P u m)

lemma hull_mem (a : u ≤ v) (b : v < u+m) : Inside P (hull P u m) v := by
  unfold Inside hull
  exact ⟨Submodule.subset_span ⟨v,a,b,Or.inl rfl⟩,Submodule.subset_span ⟨v,a,b,Or.inr rfl⟩⟩

lemma hull_le (f : ∀ i : ℤ,u ≤ i → i < u+m → Inside P W i) : hull P u m ≤ W := by
  unfold hull
  apply Submodule.span_le.mpr
  rintro x ⟨i,a,b,h|h⟩
  · exact h.symm ▸ (f i a b).1
  exact h.symm ▸ (f i a b).2

lemma nested (P : Route F) (a : u ≤ v) (b : v+n ≤ u+m) : hull P v n ≤ hull P u m := by
  exact hull_le fun _ h k => hull_mem (a.trans h) (k.trans_le b)

def Stable (G : SigmaCorrespondence.Graph L) (P : Route F) (W : Submodule F L) :=
  (∀ x ∈ W,∃ y ∈ W,G x y) ∧
    ∀ R : Subring L,(∀ x ∈ F,x ∈ R) → (∀ j,P.A j ∈ R ∧ P.Q j ∈ R) → ∀ y ∈ W,y ∈ R

lemma stable (f : G.Fixes F) (e : hull P u m=W)
    (a : ∀ i : ℤ,u ≤ i → i < u+m →
      ∃ j : ℤ, Match G P i j ∧ Inside P W j) : Stable G P W := by
  refine ⟨?_,?_⟩
  · intro x h
    rw [←e,hull] at h
    induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,l,r,t⟩ := hx
      obtain ⟨j,g,b⟩ := a i l r
      rcases t with rfl|rfl
      · exact ⟨_,b.1,g.1⟩
      exact ⟨_,b.2,g.2⟩
    | zero => exact ⟨_,W.zero_mem,G.zero⟩
    | add _ _ _ _ s t =>
      obtain ⟨_,c,g⟩ := s
      obtain ⟨_,d,k⟩ := t
      exact ⟨_,W.add_mem c d,G.add g k⟩
    | smul b _ _ s =>
      obtain ⟨y,c,g⟩ := s
      exact ⟨b • y,W.smul_mem b c,G.mul (f _ b.property) g⟩
  intro R c d y h
  rw [←e,hull] at h
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,_,_,rfl|rfl⟩ := hx
    · exact (d i).1
    exact (d i).2
  | zero => exact R.zero_mem
  | add _ _ _ _ s t => exact R.add_mem s t
  | smul b _ _ s => exact R.mul_mem (c _ b.property) s

lemma Stable.image (s : Stable G P W) (a : Match G P u v) (b : Inside P W u) :
    Inside P W v := by
  have k (x y : L) (h : x ∈ W) (m : G x y) : y ∈ W := by
    obtain ⟨z,d,i⟩ := s.1 x h
    exact (G.eq i m).mp rfl ▸ d
  exact ⟨k _ _ b.1 a.1,k _ _ b.2 a.2⟩

#print axioms hull_mem
#print axioms hull_le
#print axioms nested
#print axioms stable
#print axioms Stable.image
end
end SigmaExtended
