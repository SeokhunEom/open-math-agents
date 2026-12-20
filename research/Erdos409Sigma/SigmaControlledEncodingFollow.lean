import SigmaControlledEncodingView

/-! The normalized image of each offset belongs to its fixed finite level. -/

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

lemma fixed (w : I → Triple K)
    (a : ∀ i,AlgebraicIndependent K (axis P i))
    (h : ∀ i,∃ j,w j≠0 ∧ MvPolynomial.aeval ![P.A i,P.Q i,P.Q (i+1)] (w j)=0)
    (c : ∀ i j,(J i j : L)=axis P i j) (f : B →ₐ[K] Omega K) (u : ℤ)
    (e : ∀ j,f (J u j)=symbol K j) :
    ∀ n,view J f u n∈levels (symbol K) w n := by
  refine follow _ ?_ ?_ (move c f u) ?_
  · funext j
    simpa only [view,Nat.cast_zero,add_zero] using e j
  · intro n
    apply independent f (J (u+n))
    simp only [c]
    exact a _
  · intro i
    let v := u+(i:ℤ)
    obtain ⟨j,k,b⟩ := h v
    refine ⟨j,k,?_⟩
    simp only [view,Nat.cast_add,Nat.cast_one,←add_assoc]
    apply vanish
    simpa only [c,axis,↓reduceIte,Bool.false_eq_true] using! b

#print axioms fixed
end
end SigmaControlledEncoding
