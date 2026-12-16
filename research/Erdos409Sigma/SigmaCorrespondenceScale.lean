import SigmaCorrespondenceMotion

/-! A change in the known prime by a scalar transports to a scalar on the next one. -/

namespace SigmaCorrespondence
noncomputable section
open IntermediateField Polynomial Module Finset
open scoped Classical
variable {L : Type} [Field L] {F K : Subfield L}
variable {x y z x' y' z' : L} {i j k d m n : ℕ}
variable {G : Graph L} {B : IntermediateField F L} {D E : Derivation F L L} {S : Set L}
variable {a q r b c t w u v a' q' r' b' c' t' w' : L}

lemma Motion.scale [CharZero L] (f : G.Fixes F) (s : Motion F a q r z)
    (s' : Motion F a' q' r' z') (i : G a a') (j : G q q') (k : G r (t*r'))
    (g : t ∈ F) (p : t≠0) (m : r≠0) (n : r'≠0) :
    ∃ y ∈ F,y≠0 ∧ G z (y*z') := by
  obtain ⟨h,D,E,u,b,c,d,e⟩ := s
  obtain ⟨_,D',E',v,b',c',d',e'⟩ := s'
  have l := compare_flow f b b' h i j k
  have dt : D' t=0 := D'.map_algebraMap (⟨t,g⟩ : F)
  have et : E' t=0 := E'.map_algebraMap (⟨t,g⟩ : F)
  have w : flow D' E' a' q' (t*r') = t*flow D' E' a' q' r' := by
    simp only [flow,Derivation.leibniz,dt,et,smul_eq_mul]
    ring
  rw [e,w,e'] at l
  refine ⟨v/u,F.div_mem c' c,div_ne_zero d' d,?_⟩
  convert! G.div l (G.mul k (f _ c)) using 1 <;> field_simp

#print axioms Motion.scale
end
end SigmaCorrespondence
