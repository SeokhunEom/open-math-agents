import SigmaCorrespondenceImplicit

/-! Encode the two coordinate derivatives and the nonzero constant factor in the three-base equation. -/

namespace SigmaCorrespondence
noncomputable section
open IntermediateField Polynomial Module Finset
open scoped Classical
variable {L : Type} [Field L] {F K : Subfield L}
variable {x y z x' y' z' : L} {i j k d m n : ℕ}
variable {G : Graph L} {B : IntermediateField F L} {D E : Derivation F L L} {S : Set L}
variable {a q r b c t w u v a' q' r' b' c' t' w' : L}

def phi {R : Type} [CommRing R] (y : R) := y^2+y+1

def flow (D E : Derivation F L L) (a q r : L) :=
  phi q * E r-(a+1)*(2*q+1)*D r

structure Axes (D E : Derivation F L L) (a q : L) : Prop where
  da : D a=1
  dq : D q=0
  ea : E a=0
  eq : E q=1

def Motion (F : Subfield L) (a q r z : L) :=
  IsAlgebraic (adjoin F ({a,q} : Set L)) r ∧
    ∃ (D E : Derivation F L L) (s : L),Axes D E a q ∧ s ∈ F ∧ s≠0 ∧ flow D E a q r=r*z*s

lemma Graph.phi (G : Graph L) (h : G x y) : G (phi x) (phi y) :=
  G.add (G.add (G.pow h 2) h) G.one

lemma compare_flow [CharZero L] {D' E' : Derivation F L L}
    (f : G.Fixes F) (b : Axes D E a q) (c : Axes D' E' a' q')
    (h : IsAlgebraic (adjoin F ({a,q} : Set L)) r)
    (i : G a a') (j : G q q') (k : G r r') :
    G (flow D E a q r) (flow D' E' a' q' r') := by
  have u := axes (D:=D) (E:=D') f i j k h (by rw [b.da,c.da];exact G.one)
    (by rw [b.dq,c.dq];exact G.zero)
  have v := axes (D:=E) (E:=E') f i j k h (by rw [b.ea,c.ea];exact G.zero)
    (by rw [b.eq,c.eq];exact G.one)
  have t : G (2:L) 2 := by simpa using G.nat 2
  exact G.sub (G.mul (G.phi j) v) (G.mul (G.mul (G.add i G.one)
    (G.add (G.mul t j) G.one)) u)

#print axioms Graph.phi
#print axioms compare_flow
end
end SigmaCorrespondence
