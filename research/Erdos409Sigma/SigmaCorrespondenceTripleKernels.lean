import SigmaCorrespondenceTriads

/-! Independence of the first two entries bounds the possible kernels on each triple. -/

namespace SigmaCorrespondence
noncomputable section
open Polynomial Module Finset
open scoped Classical
variable {L : Type} [Field L] {F K : Subfield L}
variable {R : Type} [CommRing R] {f g : R →+* L} {x y z x' y' z' : L}
variable {P : Path F} {u v : ℤ} {m n : ℕ} {G : Graph L}
open SigmaTilt (put Plane Form)
variable {B : Type} [Field B] {a q r a' q' r' : L}

def axesOf (P : Path F) (i : ℤ) (b : Bool) := if b then P.A i else P.Q i

def specialize (K : Subfield L) (P : Path F) (i : ℤ) :=
  put (algebraMap K L) (axesOf P i) (P.Q (i+1))

lemma few {I : Type} [Finite I] (w : I → Triple K)
    (a : ∀ i,AlgebraicIndependent K (axesOf P i))
    (b : ∀ i,∃ j,w j ≠ 0 ∧ MvPolynomial.aeval (args P i) (w j)=0) :
    (Set.range (fun i => zeros (specialize K P i))).Finite := by
  refine finite_range (specialize K P) ?_ (fun j => asForm K (w j)) ?_
  · intro i x k
    rw [specialize,SigmaTilt.put_C,←MvPolynomial.aeval_eq_eval₂Hom] at k
    exact (a i) (k.trans (map_zero _).symm)
  intro i
  obtain ⟨j,h,k⟩ := b i
  refine ⟨j,asForm_ne h,?_⟩
  rw [specialize,←RingHom.comp_apply,put_form,←MvPolynomial.aeval_eq_eval₂Hom]
  exact k

lemma classified (h : zeros (specialize K P u) = zeros (specialize K P v)) :
    (bridge h).Fixes K ∧ Triad (bridge h) P u v := by
  have e := cross h
  unfold specialize at e
  refine ⟨?_,⟨?_,?_⟩,?_⟩
  · intro x a
    simpa only [SigmaTilt.put_C_C] using! e (C (MvPolynomial.C (⟨x,a⟩ : K)))
  · simpa only [SigmaTilt.put_C_X] using! e (C (MvPolynomial.X true))
  · simpa only [SigmaTilt.put_C_X] using! e (C (MvPolynomial.X false))
  simpa only [SigmaTilt.put_X] using! e X

#print axioms few
#print axioms classified
end
end SigmaCorrespondence
