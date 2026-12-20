import SigmaCoding3View

/-! Embedding from any position lands in the same finite levels. -/

namespace SigmaCoding3
noncomputable section
open IntermediateField Polynomial Module Finset
open scoped Classical
open SigmaMatch3 (Route Match Types)
open SigmaEncoding (join fixes)
variable {L M : Type} [Field L] [Field M] {F K : Subfield L}
variable {B H : IntermediateField K L} {P : Route F} {u v : ℤ} {n m : ℕ}
variable [Algebra K M] {I : Type} [Fintype I] {J : ℤ → Fin 3 → B}

lemma fixed (w : I → Quad K)
    (a : ∀ i,AlgebraicIndependent K (axis P i))
    (h : ∀ i,∃ j,w j≠0 ∧ MvPolynomial.aeval ![P.A i,P.Q i,P.Q (i+1),P.Q (i+1+1)] (w j)=0)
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
    simpa [c,axis,v] using! b

#print axioms fixed
end
end SigmaCoding3
