import SigmaControlledIterates
import SigmaControlledOffset
import SigmaControlledFlat

/-! The final matched position makes room for both new height tests. -/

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

lemma Known.fit (s : Known G P W u p k) (e : Acts G W g) (a : 2 ≤ p)
    (h : Clean P (Interval P u m) (Interval P u (p.toNat+m+1)))
    (j : ℤ) (b : m+1 ≤ j) (c : j ≤ k+1) :
    P.Fit (g (P.A (u+j))) ∧ P.Fit (g (P.Q (u+j))) := by
  obtain ⟨q,z,l,r,t⟩ := earlier m a j b
  have f (i : ℤ) (v : u ≤ i) (y : i < u+m) :
      P.Low ((g^(q+1)) (P.A i)) ∧ P.Low ((g^(q+1)) (P.Q i)) := by
    obtain ⟨x,w⟩ := s.iterate e a (i-u) (by omega) (q+1) (by
      rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      omega)
    rw [show u+(i-u)=i by omega] at x w
    rw [x,w]
    exact P.low _
  have d := h (g^(q+1)) (by
    rintro x ⟨i,v,y,rfl|rfl⟩
    · exact (f i v y).1
    exact (f i v y).2)
  have x := d (P.A (u+z)) ⟨u+z,by omega,by omega,Or.inl rfl⟩
  have y := d (P.Q (u+z)) ⟨u+z,by omega,by omega,Or.inr rfl⟩
  obtain ⟨o,w⟩ := s.iterate e a z (by omega) q (by omega)
  rw [pow_succ',Module.End.mul_apply,o,← t] at x
  rw [pow_succ',Module.End.mul_apply,w,← t] at y
  exact ⟨x,y⟩

#print axioms Known.fit
end
end SigmaControlled
