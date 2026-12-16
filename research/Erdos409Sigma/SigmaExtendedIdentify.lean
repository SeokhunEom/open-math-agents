import SigmaExtendedRoute

/-! Proportionality of a matched next base by arithmetic rigidity in the common subring. -/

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

lemma outside (f : G.Fixes F) (g : G x y) (h : x∉F) : y∉F := by
  intro k
  exact h (((G.eq g (f _ k)).mpr rfl).symm ▸ k)

lemma Match.identify (f : G.Fixes F) (b : Match G P u v)
    (m : G (P.A (u+1)) x) (j : G (P.Q (u+1)) y)
    (c : x∈P.T) (d : y∈P.T) :
    ∃ t∈F,t≠0 ∧ G (P.Q (u+1)) (t*P.Q (v+1)) := by
  have e := (P.step u).transfer b.1 b.2 j m
  have k : x*y^2=P.A (v+1)*P.Q (v+1)^2 :=
    add_right_cancel (e.trans (Eq.symm (P.step v)))
  obtain ⟨t,h,n,rfl⟩ := P.rigid (v+1) _ _ c d (outside f j (P.nonconstant _)) k
  exact ⟨t,h,n,j⟩

#print axioms outside
#print axioms Match.identify
end
end SigmaExtended
