import SigmaControlledLinear

/-! Calculate powers of a lifted correspondence on the known part of the word. -/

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

def Known (G : SigmaCorrespondence.Graph L) (P : Route F) (W : Submodule F L)
    (u p : ℤ) (k : ℕ) :=
  (∀ i : ℤ,0 ≤ i → i < k → Match G P (u+i) (u+p+i)) ∧
    (∀ i : ℤ,0 ≤ i → i < k+p → Inside P W (u+i))

variable {g : L →ₗ[F] L}

lemma Known.one (s : Known G P W u p k) (e : Acts G W g) (a : 2 ≤ p)
    (i : ℤ) (b : 0 ≤ i) (c : i < k) :
    g (P.A (u+i))=P.A (u+(i+p)) ∧ g (P.Q (u+i))=P.Q (u+(i+p)) := by
  obtain ⟨m,n⟩ := s.1 i b c
  obtain ⟨x,y⟩ := s.2 i b (by omega)
  rw [show u+(i+p)=u+p+i by omega]
  exact ⟨(G.eq (e _ x).2 m).mp rfl,(G.eq (e _ y).2 n).mp rfl⟩

lemma Known.iterate (s : Known G P W u p k) (e : Acts G W g) (a : 2 ≤ p)
    (i : ℤ) (b : 0 ≤ i) (q : ℕ) (c : i+q*p < k+p) :
    (g^q) (P.A (u+i))=P.A (u+(i+q*p)) ∧ (g^q) (P.Q (u+i))=P.Q (u+(i+q*p)) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.cast_succ,add_mul,one_mul,← add_assoc i] at c ⊢
    obtain ⟨r,t⟩ := ih (by omega)
    rw [pow_succ',Module.End.mul_apply,Module.End.mul_apply,r,t]
    exact s.one e a _ (add_nonneg b (mul_nonneg (Nat.cast_nonneg q) (by omega))) (by omega)

#print axioms Known.one
#print axioms Known.iterate
end
end SigmaControlled
