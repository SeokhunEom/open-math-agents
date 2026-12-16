import SigmaCorrespondenceConvert

/-! Matched triples respect every rational prediction over the fixed field. -/

namespace SigmaCorrespondence
noncomputable section
open Polynomial Module Finset
open scoped Classical
variable {L : Type} [Field L] {F K : Subfield L}
variable {R : Type} [CommRing R] {f g : R →+* L} {x y z x' y' z' : L}
variable {P : Path F} {u v : ℤ} {m n : ℕ} {G : Graph L}
open SigmaTilt (put Plane Form)
variable {B : Type} [Field B] {a q r a' q' r' : L}

def args (P : Path F) (u : ℤ) := ![P.A u,P.Q u,P.Q (u+1)]

def Implements (P : Path F) (u : ℤ) (s : Triple K × Triple K) :=
  P.Q (u+2) = MvPolynomial.aeval (args P u) s.1 / MvPolynomial.aeval (args P u) s.2

def Triad (G : Graph L) (P : Path F) (u v : ℤ) :=
  Match G P u v ∧ G (P.Q (u+1)) (P.Q (v+1))

lemma Triad.evaluate (d : Triad G P u v) (e : G.Fixes K) (t : Triple K) :
    G (MvPolynomial.aeval (args P u) t) (MvPolynomial.aeval (args P v) t) := by
  induction t using MvPolynomial.induction_on with
  | C x =>
    rw [MvPolynomial.aeval_C,MvPolynomial.aeval_C]
    exact e _ x.property
  | add _ _ a b => rw [map_add,map_add];exact G.add a b
  | mul_X _ i h =>
    rw [map_mul,map_mul,MvPolynomial.aeval_X,MvPolynomial.aeval_X]
    apply G.mul h
    fin_cases i
    · exact d.1.1
    · exact d.1.2
    exact d.2

lemma Triad.next (d : Triad G P u v) (e : G.Fixes K) {s : Triple K × Triple K}
    (i : Implements P u s) (j : Implements P v s) :
    Triad G P (u+1) (v+1) := by
  refine ⟨d.1.next d.2,?_⟩
  rw [show u+1+1=u+2 by omega,show v+1+1=v+2 by omega,
    show P.Q (u+2)=_ from i,show P.Q (v+2)=_ from j]
  exact G.div (d.evaluate e _) (d.evaluate e _)

#print axioms Triad.evaluate
#print axioms Triad.next
end
end SigmaCorrespondence
