import SigmaCorrespondenceResidual

/-! Two-sided prime words with a separating local ring at each new prime. -/

namespace SigmaCorrespondence
noncomputable section
open IntermediateField Polynomial Module Finset
open scoped Classical
variable {L : Type} [Field L] {F K : Subfield L}
variable {x y z x' y' z' : L} {i j k d m n : ℕ}
variable {G : Graph L} {B : IntermediateField F L} {D E : Derivation F L L} {S : Set L}
variable {a q r b c t w u v a' q' r' b' c' t' w' : L}

structure Path (F : Subfield L) where
  A : ℤ → L
  Q : ℤ → L
  nz : ∀ i,Q i ≠ 0
  step : ∀ i,Step (A i) (Q i) (A (i+1)) (Q (i+1))
  motion : ∀ i,Motion F (A i) (Q i) (Q (i+1)) (Q (i+2))
  regular : ∀ i,∃ R : Subring L,(∀ x ∈ F,x ∈ R) ∧ (∀ j,A j ∈ R ∧ Q j ∈ R) ∧
    Separates F R (Q i) (Q (i+1))

variable {P : Path F} {u v : ℤ}

def Match (G : Graph L) (P : Path F) (u v : ℤ) :=
  G (P.A u) (P.A v) ∧ G (P.Q u) (P.Q v)

lemma Match.next (a : Match G P u v) (b : G (P.Q (u+1)) (P.Q (v+1))) :
    Match G P (u+1) (v+1) := by
  have g := (P.step u).next (P.step v) a.1 a.2 (t:=1) (by simpa using b) (P.nz _) (P.nz _)
  exact ⟨by simpa using g,b⟩

#print axioms Match.next
end
end SigmaCorrespondence
