import SigmaExtendedRatio

/-! Force exact agreement of the next coordinate using the inverse of the transported scale. -/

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

def Image (G : SigmaCorrespondence.Graph L) (P : Route F) (i : ℤ) :=
  (∃ x∈P.T,G (P.A i) x) ∧ (∃ y∈P.T,G (P.Q i) y)

lemma Match.extend [CharZero L] (f : G.Fixes F) (a : Match G P u v)
    (b : Match G P (u+1) (v+1)) (m : u+1<v)
    (k : Ready G P u v) (b₂ : Image G P (u+2)) (b₃ : Image G P (u+3)) :
    Match G P (u+2) (v+2) ∧ Ready G P (u+1) (v+1) := by
  have h (i : ℤ) : i+1+1=i+2 := by omega
  obtain ⟨⟨_,c₁,g₁⟩,⟨_,c₂,g₂⟩⟩ := b₂
  rw [←h u] at g₁ g₂
  obtain ⟨t,ht,nt,g⟩ := b.identify f g₁ g₂ c₁ c₂
  rw [h,h] at g
  have l₃ := P.step (u+1)
  have l₄ := P.step (v+1)
  simp only [h] at l₃ l₄
  have n := l₃.next l₄ b.1 b.2 g (P.nz _) (P.nz _)
  obtain ⟨⟨_,e,gy⟩,⟨_,e₁,gw⟩⟩ := b₃
  by_cases a₀ : Alternative F P.A P.Q P.T
  case neg =>
    have z : t=1 := by
      by_contra j₀
      have v₀ := outside f gw (P.nonconstant _)
      rw [show u+3=u+2+1 by omega] at gy gw
      exact a₀ ⟨v+2,_,_,t,e,e₁,v₀,ht,nt,j₀,(P.step (u+2)).transfer n g gw gy⟩
    subst t
    refine ⟨?_,Or.inl fun r => (a₀ r).elim⟩
    simpa only [one_pow,div_one,one_mul,Match] using And.intro n g
  have d := (P.motion u).compare f (P.motion v) a.1 a.2 (t:=1) (by simpa using b.2)
    F.one_mem one_ne_zero (P.nz _) (P.nz _) g (P.nz _) (P.nz _) nt
  obtain ⟨j,c⟩ := k.advance f a₀ m d ht nt
  obtain ⟨w,hw,gw⟩ := image_ratio f a₀ b g gw ht nt c
  rw [show u+3=u+2+1 by omega] at gy gw
  rw [show v+3=v+2+1 by omega] at gw
  have r := (P.step (u+2)).transfer n g gw gy
  have x := P.regular (v+2)
  have z := (P.separate (v+2)).unique (P.step (v+2)) r nt (P.nz _) ht
    (x (P.base _ ht)) hw (x (P.coords _).1) (x e) (x (P.coords _).2) (x (P.coords _).2)
  subst t
  refine ⟨?_,j⟩
  simpa only [one_pow,div_one,one_mul,Match] using And.intro n g

#print axioms Match.extend
end
end SigmaExtended
