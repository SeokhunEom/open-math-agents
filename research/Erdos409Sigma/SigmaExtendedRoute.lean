import SigmaExtendedTransport
import SigmaExtendedFlux

/-! Two-sided words with scale factors lying on a common algebraic curve. -/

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

def Alternative (F : Subfield L) (A Q : ℤ → L) (T : Subring L) :=
  ∃ (i : ℤ) (x y t : L), x∈T ∧ y∈T ∧ y∉F ∧ t∈F ∧ t≠0 ∧ t≠1 ∧
    Step (A i/t^2) (t*Q i) x y

structure Route (F : Subfield L) where
  A : ℤ → L
  Q : ℤ → L
  S : ℤ → L
  T : Subring L
  R : ℤ → Subring L
  nz : ∀ i,Q i ≠ 0
  nonconstant : ∀ i,Q i ∉ F
  scale : ∀ i,S i ≠ 0
  step : ∀ i,Step (A i) (Q i) (A (i+1)) (Q (i+1))
  motion : ∀ i,Flux F (A i) (Q i) (Q (i+1)) (Q (i+2)) (S i)
  base : ∀ x∈F,x∈T
  coords : ∀ i,A i∈T ∧ Q i∈T
  rigid : ∀ i x y,x∈T → y∈T → y∉F → x*y^2=A i*Q i^2 → ∃ t∈F,t≠0 ∧ y=t*Q i
  regular : ∀ i,T ≤ R i
  separate : ∀ i,Separates F (R i) (Q i) (Q (i+1))
  curve : Alternative F A Q T → ∀ i j,S i∉F → IsAlgebraic (adjoin F {S i}) (S j)
  unit : Alternative F A Q T → ∀ i j x,S i∉F → IsAlgebraic (adjoin F {S i}) x → x∈R j

variable {P : Route F} {u v p h : ℤ} {W : Submodule F L}

def Match (G : SigmaCorrespondence.Graph L) (P : Route F) (u v : ℤ) :=
  G (P.A u) (P.A v) ∧ G (P.Q u) (P.Q v)

lemma Match.next (a : Match G P u v) (b : G (P.Q (u+1)) (P.Q (v+1))) :
    Match G P (u+1) (v+1) := by
  have g := (P.step u).next (P.step v) a.1 a.2 (t:=1) (by simpa using b) (P.nz _) (P.nz _)
  exact ⟨by simpa using g,b⟩

#print axioms Match.next
end
end SigmaExtended
