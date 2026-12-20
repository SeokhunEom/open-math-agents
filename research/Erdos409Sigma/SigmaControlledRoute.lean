import SigmaPackBoxForbid
import SigmaPackBoxExponent

/-! A propagation criterion using small images under linear maps on the coordinate span. -/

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

def Limited (F : Subfield L) (Low Fit : L → Prop) :=
  ∀ (I : Type) [Fintype I],∃ d : ℕ,0<d ∧
    ∀ (f : Fin d → L →ₗ[F] L) (s : I → L) (v : Fin d → L),
      (∀ i,v i∈Submodule.span F (Set.range s)) →
      (∀ j i,Low (f i (s j))) →
      (∀ j i,i < j → Low (f i (v j))) →
      (∀ j,¬Fit (f j (v j))) → False

structure Route (F : Subfield L) where
  A : ℤ → L
  Q : ℤ → L
  T : Subring L
  Low : L → Prop
  Fit : L → Prop
  nz : ∀ i,Q i ≠ 0
  step : ∀ i, Step (A i) (Q i) (A (i+1)) (Q (i+1))
  base : ∀ x∈F,x∈T
  coords : ∀ i,A i∈T ∧ Q i∈T
  low : ∀ i,Low (A i) ∧ Low (Q i)
  limit : Limited F Low Fit
  check : ∀ (G : SigmaCorrespondence.Graph L),G.Fixes F →
    ∀ i j : ℤ,G (A i) (A j) → G (Q i) (Q j) →
    ∀ b r x y, G (A (i+1)) b → G (Q (i+1)) r → G (A (i+2)) x → G (Q (i+2)) y →
    b∈T → r∈T → x∈T → y∈T → Fit b → Fit r → Fit x → Fit y →
    G (A (i+1)) (A (j+1)) ∧ G (Q (i+1)) (Q (j+1))

def Match (G : SigmaCorrespondence.Graph L) (P : Route F) (u v : ℤ) :=
  G (P.A u) (P.A v) ∧ G (P.Q u) (P.Q v)

#print axioms Limited
#print axioms Route.check
#print axioms Match
end
end SigmaControlled
