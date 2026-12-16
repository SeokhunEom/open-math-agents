import SigmaSeparationLine

/-! Algebraic exponential solutions force rational residues. -/

namespace SigmaSeparation
noncomputable section
open scoped Classical
open Polynomial
variable {K L : Type} [Field K] [Field L] [Algebra K L] {x : L}
open Finset
variable {D : Derivation K L L} {s y : L}
open IntermediateField
variable {f g : K[X]}

lemma residues (e : D x=aeval x f) (h : Transcendental K x)
    (hf : Irreducible f) (mf : f.Monic) (dp : 0<f.degree)
    (a : IsAlgebraic (adjoin K {x}) y) (n : y≠0) (k : D y=aeval x g*y) :
    ∃ d i j : ℕ, d ≠ 0 ∧
      (d:L)*aeval x g+j*aeval x (derivative f)=i*aeval x (derivative f) := by
  obtain ⟨d,w,v,b,r,t⟩ := rational _ (stable e) (value _ _) a n k
  obtain ⟨p,q,rfl⟩ := (mem_adjoin_simple_iff _ _).mp b
  have u : p≠0 := by rintro rfl; simp at r
  have z : q≠0 := by rintro rfl; simp at r
  have o := fraction (g:=C (d:K)*g) e h r (by simpa using t)
  obtain ⟨i,j,l⟩ := integer hf mf dp u z o
  exact ⟨d,i,j,w,by simpa using congrArg (aeval x) l⟩

#print axioms residues
end
end SigmaSeparation
