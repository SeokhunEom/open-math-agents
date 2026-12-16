import SigmaCorrespondenceStable

/-! Propagation of an overlap of lag at least two. -/

namespace SigmaCorrespondence
noncomputable section
open IntermediateField Polynomial Module Finset
open scoped Classical
variable {L : Type} [Field L] {F K : Subfield L}
variable {x y z x' y' z' : L} {i j k d m n : ℕ}
variable {G : Graph L} {B : IntermediateField F L} {D E : Derivation F L L} {S : Set L}
variable {P : Path F} {u v p h : ℤ} {W : Submodule F L}

def Seed (G : Graph L) (P : Path F) (W : Submodule F L) (u p : ℤ) :=
  Match G P u (u+p) ∧ Match G P (u+1) (u+p+1) ∧
    ∀ i : ℤ,u ≤ i → i ≤ u+p+1 → Inside P W i

lemma Seed.advance [CharZero L] (s : Stable G P W) (f : G.Fixes F) (d : 2 ≤ p)
    (b : Seed G P W u p) : Seed G P W (u+1) p := by
  obtain ⟨y,c,g⟩ := s.1 _ (b.2.2 (u+3) (by omega) (by omega)).1
  have e := b.1.extend f b.2.1 ⟨y,g,fun R l r => s.2 R l r y c⟩
  rw [Seed,show u+1+p=u+p+1 by omega,show u+1+1=u+2 by omega,show u+p+1+1=u+p+2 by omega]
  refine ⟨b.2.1,e,?_⟩
  intro i l r
  by_cases k : i=u+p+2
  · rw [k]
    exact s.image e (b.2.2 _ (by omega) (by omega))
  exact b.2.2 _ (by omega) (by omega)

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
  exact ⟨e.1,e.2.2 _ le_rfl (by omega)⟩

#print axioms Seed.advance
#print axioms Seed.after
end
end SigmaCorrespondence
