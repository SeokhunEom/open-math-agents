import SigmaMatch3Recurrence

/-! Split off a fourth variable for specialization over an independent triple. -/

namespace SigmaCoding3
noncomputable section
open Polynomial
open scoped Classical
variable {B : Type} [Field B]

abbrev Form (B : Type) [Field B] := Polynomial (MvPolynomial (Fin 3) B)

def put {S : Type} [CommRing S] (e : B →+* S) (v : Fin 3 → S) (z : S) : Form B →+* S :=
  Polynomial.eval₂RingHom (MvPolynomial.eval₂Hom e v) z

abbrev Quad (B : Type) [Field B] := MvPolynomial (Fin 4) B

def asForm (B : Type) [Field B] : Quad B →+* Form B :=
  MvPolynomial.eval₂Hom (C.comp MvPolynomial.C)
    ![C (MvPolynomial.X 0),C (MvPolynomial.X 1),C (MvPolynomial.X 2),X]

lemma put_form {S : Type} [CommRing S] (e : B →+* S) (v : Fin 3 → S) (z : S) :
    (put e v z).comp (asForm B) =
      MvPolynomial.eval₂Hom e ![v 0,v 1,v 2,z] := by
  apply MvPolynomial.ringHom_ext
  · intro x
    simp [asForm,put]
  intro i
  fin_cases i <;> simp [asForm,put]

lemma asForm_ne {p : Quad B} (h : p≠0) : asForm B p≠0 := by
  let v : Fin 3 → Quad B := ![MvPolynomial.X 0,MvPolynomial.X 1,MvPolynomial.X 2]
  have k : (put MvPolynomial.C v (MvPolynomial.X 3)).comp (asForm B) =
      RingHom.id (Quad B) := by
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
end SigmaCoding3
