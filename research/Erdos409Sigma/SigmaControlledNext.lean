import SigmaControlledBuffer

/-! Supply the two graph evaluations and height bounds to extend the match. -/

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

variable {g : L →ₗ[F] L}

lemma Known.next (s : Known G P W u p k) (e : Acts G W g) (a : 2 ≤ p)
    (h : Clean P (Interval P u m) (Interval P u (p.toNat+m+1))) (b : m+1 ≤ k)
    (f : G.Fixes F) (w : Stable G P W) : Match G P (u+k) (u+p+k) := by
  obtain ⟨o,r⟩ := s.1 ((k:ℤ)-1) (by omega) (by omega)
  have t := w.2 P.T P.base P.coords
  have y (i : ℤ) (l : k ≤ i) (c : i ≤ k+1) :
      G (P.A (u+i)) (g (P.A (u+i))) ∧ G (P.Q (u+i)) (g (P.Q (u+i))) ∧
      g (P.A (u+i)) ∈ P.T ∧ g (P.Q (u+i)) ∈ P.T ∧
      P.Fit (g (P.A (u+i))) ∧ P.Fit (g (P.Q (u+i))) := by
    obtain ⟨x,y⟩ := s.2 i (by omega) (by omega)
    exact ⟨(e _ x).2,(e _ y).2,t _ (e _ x).1,t _ (e _ y).1,s.fit e a h i (by omega) c⟩
  obtain ⟨d₁,d₂,c₁,c₂,h₁,h₂⟩ := y k le_rfl (by omega)
  obtain ⟨d₃,d₄,c₃,c₄,h₃,h₄⟩ := y (k+1) (by omega) le_rfl
  have z := P.check G f _ _ o r
  rw [show u+((k:ℤ)-1)+1=u+k by omega,show u+p+((k:ℤ)-1)+1=u+p+k by omega,
    show u+((k:ℤ)-1)+2=u+(k+1) by omega] at z
  exact z _ _ _ _ d₁ d₂ d₃ d₄ c₁ c₂ c₃ c₄ h₁ h₂ h₃ h₄

#print axioms Known.next
end
end SigmaControlled
