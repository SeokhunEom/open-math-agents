import SigmaBandHeight

/-! Relate the scale factors even if the second following coordinate is only known up to a field element. -/

namespace SigmaExtended
noncomputable section
open IntermediateField Polynomial Module Finset
open scoped Classical
variable {L : Type} [Field L] {F K : Subfield L}
variable {x y z x' y' z' : L} {i j k d m n : ℕ}
variable {G : SigmaCorrespondence.Graph L} {B : IntermediateField F L} {D E : Derivation F L L} {S : Set L}
variable {a q r b c t w u v a' q' r' b' c' t' w' : L}
open SigmaCorrespondence
open OAI.NumberTheory.Transcendence.FieldDerivation
variable {s s' : L}

def Flux (F : Subfield L) (a q r z s : L) :=
  IsAlgebraic (adjoin F ({a,q} : Set L)) r ∧
    ∃ (D E : Derivation F L L),Axes D E a q ∧ flow D E a q r=r*z*s

lemma Flux.compare [CharZero L] (f : G.Fixes F) (g : Flux F a q r z s)
    (g' : Flux F a' q' r' z' s') (i : G a a') (j : G q q') (k : G r (t*r'))
    (h : t ∈ F) (p : t≠0) (m : r≠0) (n : r'≠0)
    (l : G z (v*z')) (o : z≠0) (d : z'≠0) (b₀ : v≠0) :
    G s (v⁻¹*s') := by
  obtain ⟨u,D,E,b,e⟩ := g
  obtain ⟨_,D',E',b',e'⟩ := g'
  have y := compare_flow f b b' u i j k
  have dt : D' t=0 := D'.map_algebraMap (⟨t,h⟩ : F)
  have et : E' t=0 := E'.map_algebraMap (⟨t,h⟩ : F)
  have w : flow D' E' a' q' (t*r') = t*flow D' E' a' q' r' := by
    simp only [flow,Derivation.leibniz,dt,et,smul_eq_mul]
    ring
  rw [e,w,e'] at y
  convert! G.div y (G.mul k l) using 1 <;> field_simp

#print axioms Flux.compare
end
end SigmaExtended
