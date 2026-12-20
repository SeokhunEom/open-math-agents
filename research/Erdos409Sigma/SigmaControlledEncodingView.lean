import SigmaControlledFaults
import SigmaEncodingImages
import SigmaEncodingLevels

/-! Images of consecutive pairs follow the same transition in the fixed algebraic closure. -/

namespace SigmaControlledEncoding
open SigmaEncoding
noncomputable section
open IntermediateField Polynomial Module Finset
open scoped Classical
open SigmaControlled (Route Match Types)
open SigmaCorrespondence (Triple asForm asForm_ne put_form)
open SigmaTilt (put)
variable {L M : Type} [Field L] [Field M] {F K : Subfield L}
variable {B H : IntermediateField K L} {P : Route F} {u v : ℤ} {n m : ℕ}
variable [Algebra K M] {I : Type} [Fintype I] {J : ℤ → Bool → B}

def axis (P : Route F) (i : ℤ) (j : Bool) := if j then P.A i else P.Q i

def view (J : ℤ → Bool → B) (f : B →ₐ[K] M) (u : ℤ) (n : ℕ) (j : Bool) :=
  f (J (u+n) j)

lemma move (c : ∀ i j,(J i j : L)=axis P i j) (f : B →ₐ[K] M) (u : ℤ) (i : ℕ) :
    view J f u (i+1)=advance (view J f u i) (view J f u (i+1) false) := by
  funext j
  cases j
  · rfl
  let v : ℤ := u+i
  have h : J (v+1) true =
      ((J v true+1)*SigmaCorrespondence.phi (J v false)-1)/(J (v+1) false)^2 := by
    apply Subtype.ext
    simpa [SigmaCorrespondence.phi,c,axis]
      using (P.step v).form (P.nz _)
  simp only [view,advance,↓reduceIte,Nat.cast_add,Nat.cast_one,←add_assoc]
  change f (J (v+1) true) = _
  rw [h]
  simp only [SigmaCorrespondence.phi,map_div₀,map_pow,map_add,map_sub,map_mul,map_one,v]

#print axioms move
end
end SigmaControlledEncoding
