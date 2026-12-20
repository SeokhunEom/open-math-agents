import SigmaCoding3Embed
import SigmaCoding3Form

/-! Specialization at a generic triple leaves finitely many possible fourth inputs. -/

namespace SigmaCoding3
noncomputable section
open IntermediateField Polynomial Module Finset
open scoped Classical
open SigmaMatch3 (Route Match Types)
open SigmaEncoding (join fixes)
variable {L M : Type} [Field L] [Field M] {F K : Subfield L}
variable {B H : IntermediateField K L} {P : Route F} {u v : ℤ} {n m : ℕ}
variable [Algebra K M] {I : Type} [Fintype I] {J : ℤ → Fin 3 → B}

def options (x : Fin 3 → M) (p : Quad K) : Finset M :=
  ((asForm K p).map (MvPolynomial.eval₂Hom (algebraMap K M) x)).roots.toFinset

lemma listed {x : Fin 3 → M} {z : M} {p : Quad K} (a : AlgebraicIndependent K x)
    (k : p≠0) (h : MvPolynomial.aeval ![x 0,x 1,x 2,z] p=0) :
    z∈options x p := by
  have t : Function.Injective (MvPolynomial.eval₂Hom (algebraMap K M) x) := by
    intro m n e
    apply a
    simpa only [MvPolynomial.aeval_eq_eval₂Hom] using e
  apply Multiset.mem_toFinset.mpr
  have b := Polynomial.map_injective _ t
  apply (mem_roots (fun e => asForm_ne k (b (e.trans (by simp))))).mpr
  change Polynomial.eval z _ = 0
  rw [Polynomial.eval_map]
  change (put (algebraMap K M) x z).comp (asForm K) p=0
  rw [put_form,←MvPolynomial.aeval_eq_eval₂Hom]
  exact h

#print axioms listed
end
end SigmaCoding3
