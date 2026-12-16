import SigmaCorrespondencePath

/-! Two adjacent matches propagate if the source cofactor three steps ahead has a regular image. -/

namespace SigmaCorrespondence
noncomputable section
open IntermediateField Polynomial Module Finset
open scoped Classical
variable {L : Type} [Field L] {F K : Subfield L}
variable {x y z x' y' z' : L} {i j k d m n : ℕ}
variable {G : Graph L} {B : IntermediateField F L} {D E : Derivation F L L} {S : Set L}
variable {P : Path F} {u v p h : ℤ} {W : Submodule F L}

lemma Match.extend [CharZero L] (f : G.Fixes F) (a : Match G P u v)
    (b : Match G P (u+1) (v+1))
    (e : ∃ y,G (P.A (u+3)) y ∧
      ∀ R : Subring L,(∀ x ∈ F,x ∈ R) → (∀ j,P.A j ∈ R ∧ P.Q j ∈ R) → y ∈ R) :
    Match G P (u+2) (v+2) := by
  obtain ⟨y,gy,hy⟩ := e
  obtain ⟨R,c,d,s⟩ := P.regular (v+2)
  obtain ⟨t,ht,nt,g⟩ := (P.motion u).scale f (P.motion v) a.1 a.2 (t:=1)
    (by simpa using b.2) F.one_mem one_ne_zero (P.nz _) (P.nz _)
  have h (i : ℤ) : i+1+1=i+2 := by omega
  have h' (i : ℤ) : i+1+2=i+2+1 := by omega
  rw [show u+3=u+2+1 by omega] at gy
  have l₁ := P.motion (u+1)
  have l₂ := P.motion (v+1)
  have l₃ := P.step (u+1)
  have l₄ := P.step (v+1)
  simp only [h,h'] at l₁ l₂ l₃ l₄
  obtain ⟨t',ht',_,g'⟩ := l₁.scale f l₂ b.1 b.2
    g ht nt (P.nz _) (P.nz _)
  have j := l₃.next l₄ b.1 b.2 g (P.nz _) (P.nz _)
  have l := (P.step (u+2)).transfer j g g' gy
  have eq := s.unique (P.step (v+2)) l nt (P.nz _) ht (c _ ht) (c _ ht') (d _).1
    (hy R c d) (d _).2 (d _).2
  subst t
  simpa only [one_pow,div_one,one_mul,Match] using And.intro j g

#print axioms Match.extend
end
end SigmaCorrespondence
