import SigmaExtendedExtend
import SigmaExtendedStable

/-! A matched interval continues indefinitely in the presence of the scale invariant. -/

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

def Seed (G : SigmaCorrespondence.Graph L) (P : Route F) (W : Submodule F L) (u p : ℤ) :=
  Match G P u (u+p) ∧ Match G P (u+1) (u+p+1) ∧
    (∀ i : ℤ,u ≤ i → i ≤ u+p+1 → Inside P W i) ∧ Ready G P u (u+p)

lemma Seed.advance [CharZero L] (s : Stable G P W) (f : G.Fixes F) (d : 2 ≤ p)
    (b : Seed G P W u p) : Seed G P W (u+1) p := by
  have e₀ (i : ℤ) (l : u ≤ i) (r : i ≤ u+p+1) : Image G P i := by
    have h := b.2.2.1 i l r
    obtain ⟨x,c,g⟩ := s.1 _ h.1
    obtain ⟨y,k,j⟩ := s.1 _ h.2
    exact ⟨⟨x,s.2 P.T P.base P.coords x c,g⟩,⟨y,s.2 P.T P.base P.coords y k,j⟩⟩
  obtain ⟨e,k⟩ := b.1.extend f b.2.1 (by omega) b.2.2.2
    (e₀ _ (by omega) (by omega)) (e₀ _ (by omega) (by omega))
  rw [Seed,show u+1+p=u+p+1 by omega,show u+1+1=u+2 by omega,show u+p+1+1=u+p+2 by omega]
  refine ⟨b.2.1,e,?_,k⟩
  intro i l r
  by_cases k : i=u+p+2
  · rw [k]
    exact s.image e (b.2.2.1 _ (by omega) (by omega))
  exact b.2.2.1 _ (by omega) (by omega)

lemma Seed.after [CharZero L] (s : Stable G P W) (f : G.Fixes F) (d : 2 ≤ p)
    (b : Seed G P W u p) (i : ℤ) (l : u ≤ i) :
    Match G P i (i+p) ∧ Inside P W i := by
  have h : ∀ n : ℕ,Seed G P W (u+n) p := by
    intro n
    induction n with
    | zero => simpa using b
    | succ n ih =>
      rw [Nat.cast_succ,←add_assoc]
      exact ih.advance s f d
  have e := h (i-u).toNat
  rw [show u+((i-u).toNat : ℤ)=i by omega] at e
  exact ⟨e.1,e.2.2.1 _ le_rfl (by omega)⟩

#print axioms Seed.advance
#print axioms Seed.after
end
end SigmaExtended
