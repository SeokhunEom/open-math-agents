import SigmaCorrespondenceBridge
import SigmaCorrespondenceFinite

/-! Recode equations in three variables as univariate equations over a polynomial plane. -/

namespace SigmaCorrespondence
noncomputable section
open Polynomial Module Finset
open scoped Classical
variable {L : Type} [Field L] {F K : Subfield L}
variable {R : Type} [CommRing R] {f g : R →+* L} {x y z x' y' z' : L}
variable {P : Path F} {u v : ℤ} {m n : ℕ} {G : Graph L}
open SigmaTilt (put Plane Form)
variable {B : Type} [Field B] {a q r a' q' r' : L}

abbrev Triple (B : Type) [Field B] := MvPolynomial (Fin 3) B

def asForm (B : Type) [Field B] : Triple B →+* Form B :=
  MvPolynomial.eval₂Hom (C.comp MvPolynomial.C)
    ![C (MvPolynomial.X true),C (MvPolynomial.X false),X]

lemma put_form {S : Type} [CommRing S] (e : B →+* S) (v : Bool → S) (z : S) :
    (put e v z).comp (asForm B) =
      MvPolynomial.eval₂Hom e ![v true,v false,z] := by
  apply MvPolynomial.ringHom_ext
  · intro x
    simp [asForm]
  intro i
  fin_cases i <;> simp [asForm]

lemma asForm_ne {p : Triple B} (h : p≠0) : asForm B p≠0 := by
  let v : Bool → Triple B := fun b => if b then MvPolynomial.X 0 else MvPolynomial.X 1
  have k : (put MvPolynomial.C v (MvPolynomial.X 2)).comp (asForm B) =
      RingHom.id (Triple B) := by
    rw [put_form]
    apply MvPolynomial.ringHom_ext
    · intro x
      simp
    intro i
    fin_cases i <;> simp [v]
  intro g
  apply h
  have a := DFunLike.congr_fun k p
  rw [RingHom.comp_apply,g,map_zero,RingHom.id_apply] at a
  exact a.symm

#print axioms put_form
#print axioms asForm_ne
end
end SigmaCorrespondence
