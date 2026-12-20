import SigmaCoding3Form

/-! An embedding preserves independence and the four-coordinate equation. -/

namespace SigmaCoding3
noncomputable section
open IntermediateField Polynomial Module Finset
open scoped Classical
open SigmaMatch3 (Route Match Types)
open SigmaEncoding (join fixes)
variable {L M : Type} [Field L] [Field M] {F K : Subfield L}
variable {B H : IntermediateField K L} {P : Route F} {u v : ℤ} {n m : ℕ}
variable [Algebra K M] {I : Type} [Fintype I] {J : ℤ → Fin 3 → B}

lemma independent (f : B →ₐ[K] M) (x : Fin 3 → B)
    (h : AlgebraicIndependent K (fun j => (x j:L))) :
    AlgebraicIndependent K (fun j => f (x j)) := by
  intro p q e
  rw [←MvPolynomial.comp_aeval_apply x f,←MvPolynomial.comp_aeval_apply x f] at e
  apply h
  have k : MvPolynomial.aeval x p=MvPolynomial.aeval x q := f.injective e
  exact (MvPolynomial.comp_aeval_apply x B.val p).symm.trans
    ((congrArg B.val k).trans (MvPolynomial.comp_aeval_apply x B.val q))

lemma vanish (f : B →ₐ[K] M) (a q r z : B) (p : Quad K)
    (h : MvPolynomial.aeval ![(a:L),(q:L),(r:L),(z:L)] p=0) :
    MvPolynomial.aeval ![f a,f q,f r,f z] p=0 := by
  let v : Fin 4 → B := ![a,q,r,z]
  have w : MvPolynomial.aeval v p=0 := by
    rw [←map_eq_zero B.val,MvPolynomial.comp_aeval_apply v B.val]
    rw [show (fun j => B.val (v j)) = ![(a:L),(q:L),(r:L),(z:L)] by funext j;fin_cases j <;> rfl]
    exact h
  have k := congrArg f w
  rw [map_zero,MvPolynomial.comp_aeval_apply v f,
    show (fun j => f (v j)) = ![f a,f q,f r,f z] by funext j;fin_cases j <;> rfl] at k
  exact k

#print axioms independent
#print axioms vanish
end
end SigmaCoding3
