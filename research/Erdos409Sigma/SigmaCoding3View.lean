import SigmaCoding3Levels

/-! Every embedded view shifts by adjoining one base. -/

namespace SigmaCoding3
noncomputable section
open IntermediateField Polynomial Module Finset
open scoped Classical
open SigmaMatch3 (Route Match Types)
open SigmaEncoding (join fixes)
variable {L M : Type} [Field L] [Field M] {F K : Subfield L}
variable {B H : IntermediateField K L} {P : Route F} {u v : ℤ} {n m : ℕ}
variable [Algebra K M] {I : Type} [Fintype I] {J : ℤ → Fin 3 → B}

def axis (P : Route F) (i : ℤ) := ![P.A i,P.Q i,P.Q (i+1)]

def view (J : ℤ → Fin 3 → B) (f : B →ₐ[K] M) (u : ℤ) (n : ℕ) (j : Fin 3) :=
  f (J (u+n) j)

lemma move (c : ∀ i j,(J i j : L)=axis P i j) (f : B →ₐ[K] M) (u : ℤ) (i : ℕ) :
    view J f u (i+1)=advance (view J f u i) (view J f u (i+1) 2) := by
  let v : ℤ := u+i
  have h : J (v+1) 0 =
      ((J v 0+1)*SigmaCorrespondence.phi (J v 1)-1)/(J v 2)^2 := by
    apply Subtype.ext
    simpa [SigmaCorrespondence.phi,c,axis]
      using (P.step v).form (P.nz _)
  have e : J (v+1) 1=J v 2 := by
    apply Subtype.ext
    simp [c,axis]
  funext j
  simp only [view,Nat.cast_add,Nat.cast_one,←add_assoc]
  change f (J (v+1) j) = _
  fin_cases j
  · change f (J (v+1) 0) = advance (view J f u i) (f (J (v+1) 2)) 0
    rw [h]
    simp [advance,view,SigmaCorrespondence.phi,v]
  · exact congrArg f e
  rfl

#print axioms move
end
end SigmaCoding3
