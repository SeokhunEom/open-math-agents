import SigmaExtendedRoute

/-! One nonconstant matched scale controls the inverses of all matched scales. -/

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

def Safe (G : SigmaCorrespondence.Graph L) (P : Route F) :=
  Alternative F P.A P.Q P.T → ∀ (u v : ℤ) y,G (P.S u) y → y⁻¹∈P.R v

lemma Route.scale_mem (P : Route F) (d : Alternative F P.A P.Q P.T) (i j : ℤ) : P.S i∈P.R j := by
  by_cases k : P.S i∈F
  · exact P.regular j (P.base _ k)
  exact P.unit d i j _ k (P.curve d i i k)

lemma Route.inverse (f : G.Fixes F) (b : P.S u∈F)
    (k : G (P.S u) y) : y⁻¹∈P.R v := by
  rw [(G.eq k (f _ b)).mp rfl]
  exact P.regular v (P.base _ (F.inv_mem b))

lemma safe_of_move [CharZero L] (f : G.Fixes F)
    (k : G (P.S u) (t*P.S v)) (b : t∈F)
    (h : P.S u∉F) : Safe G P := by
  have g : P.S v∉F := by
    intro m
    have a := F.mul_mem b m
    exact h (((G.eq k (f _ a)).mpr rfl).symm ▸ a)
  intro d i j y e
  exact P.unit d v j _ g (transfer_field f k b (G.inv e) (P.curve d u i h).inv)

#print axioms Route.scale_mem
#print axioms Route.inverse
#print axioms safe_of_move
end
end SigmaExtended
