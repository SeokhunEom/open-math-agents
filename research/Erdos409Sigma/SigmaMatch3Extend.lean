import SigmaMatch3Route

/-! A third match follows by transporting the motion and excluding the discrepancy. -/

namespace SigmaMatch3
noncomputable section
open IntermediateField Polynomial Module Finset
open scoped Classical
open SigmaCorrespondence
variable {L : Type} [Field L] {F K : Subfield L}
variable {x y z x' y' z' : L} {i j k d m n : ℕ}
variable {G : Graph L} {B : IntermediateField F L} {D E : Derivation F L L} {S : Set L}
variable {a q r b c t w a' q' r' b' c' t' w' : L}
variable {P : Route F} {u v p h : ℤ} {W : Submodule F L}

def Image (G : Graph L) (P : Route F) (i : ℤ) :=
  (∃ x∈P.T,G (P.A i) x) ∧ (∃ y∈P.T,G (P.Q i) y)

lemma Match.extend [CharZero L] (f : G.Fixes F) (a : Match G P u v)
    (b : Match G P (u+1) (v+1))
    (e : Image G P (u+2)) (e' : Image G P (u+3)) :
    Match G P (u+2) (v+2) := by
  obtain ⟨⟨x,hx,gx⟩,y,hy,gy⟩ := e
  obtain ⟨d,hd,gd⟩ := e'.1
  have h (i : ℤ) : i+1+1=i+2 := by omega
  have k (i : ℤ) : i+2+1=i+3 := by omega
  have id := b.identify f (x:=x) (y:=y)
  simp only [h] at id
  obtain ⟨t,ht,nt,g⟩ := id gx gy hx hy
  obtain ⟨t',ht',_,g'⟩ := (P.motion u).scale f (P.motion v) b.1 a.2 b.2
    g ht nt (P.nz _) (P.nz _)
  have l₁ := P.step (u+1)
  have l₂ := P.step (v+1)
  have l₃ := P.step (u+2)
  have l₄ := P.step (v+2)
  have s := P.separate (v+2)
  simp only [h,k] at l₁ l₂ l₃ l₄ s
  have j := l₁.next l₂ b.1 b.2 g (P.nz _) (P.nz _)
  have l := l₃.transfer j g g' gd
  have r := P.regular (v+2)
  have eq := s.unique l₄ l nt (P.nz _) ht (r (P.base _ ht)) (r (P.base _ ht'))
    (r (P.coords _).1) (r hd) (r (P.coords _).2) (r (P.coords _).2)
  subst t
  simpa only [one_pow,div_one,one_mul,Match] using And.intro j g

#print axioms Match.extend
end
end SigmaMatch3
