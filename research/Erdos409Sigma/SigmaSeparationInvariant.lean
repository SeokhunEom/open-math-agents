import SigmaSeparationResidues

/-! A rational invariant for any algebraic exponential on the line with one irreducible pole. -/

namespace SigmaSeparation
noncomputable section
open scoped Classical
open Polynomial
variable {K L : Type} [Field K] [Field L] [Algebra K L] {x : L}
open Finset
variable {D : Derivation K L L} {s y : L}
open IntermediateField
variable {f g : K[X]}

lemma balanced {w t : L} (k : D y=s*y) (v : D t=w*t)
    {d i j : ℕ} (h : (d:L)*s+j*w=i*w) :
    D (t^i/(y^d*t^j))=0 := by
  rw [Derivation.leibniz_div,powers v,Derivation.leibniz,powers k,powers v]
  simp only [smul_eq_mul]
  rw [←h]
  ring

theorem invariant (e : D x=aeval x f) (h : Transcendental K x)
    (hf : Irreducible f) (mf : f.Monic) (dp : 0<f.degree)
    (a : IsAlgebraic (adjoin K {x}) y) (n : y≠0) (k : D y=aeval x g*y) :
    ∃ d i j : ℕ, d ≠ 0 ∧ D (aeval x f^i/(y^d*aeval x f^j))=0 := by
  obtain ⟨d,i,j,w,b⟩ := residues e h hf mf dp a n k
  exact ⟨d,i,j,w,balanced k (by rw [Derivation.map_aeval,smul_eq_mul,e]) b⟩

#print axioms balanced
#print axioms invariant
end
end SigmaSeparation
