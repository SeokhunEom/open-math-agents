import SigmaExtendedSafe
import SigmaExtendedIdentify

/-! Advance either through a constant stretch or via a matched generator of the scale field. -/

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

def Ready (G : SigmaCorrespondence.Graph L) (P : Route F) (u v : ℤ) :=
  Safe G P ∨ P.S u∉F ∨ ∀ i,u ≤ i → i < v → P.S i∈F

lemma Ready.advance [CharZero L] (f : G.Fixes F) (q : Alternative F P.A P.Q P.T) (r : Ready G P u v) (p : u+1<v)
    (g : G (P.S u) (t⁻¹*P.S v)) (h : t∈F) (n : t≠0) :
    Ready G P (u+1) (v+1) ∧
      ∀ j y,G (P.S (u+1)) y → y⁻¹∈P.R j := by
  by_cases k : Safe G P
  · exact ⟨Or.inl k,k q _⟩
  have c : P.S u∈F := by
    by_contra h₁
    exact k (safe_of_move f g (F.inv_mem h) h₁)
  have b := (r.resolve_left k).resolve_left (not_not.mpr c)
  have e : P.S v∈F := by
    have a := (G.eq g (f _ c)).mp rfl
    simpa only [mul_inv_cancel_left₀ n] using F.mul_mem h (a.symm ▸ c : t⁻¹*P.S v∈F)
  refine ⟨Or.inr (Or.inr ?_),fun _ _ => Route.inverse f (b (u+1) (by omega) p)⟩
  intro i l m
  rcases lt_or_eq_of_le (show i ≤ v by omega) with a|a
  · exact b _ (by omega) a
  exact a.symm ▸ e

#print axioms Ready.advance
end
end SigmaExtended
