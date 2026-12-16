import SigmaSurfaceDegreeLogarithmic

/-! Extending a prescribed transcendence basis image, following OAI Transcendence.Fields.Automorphism. -/

namespace SigmaProjection
noncomputable section
open Filter Finset IntermediateField Module OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Transcendence.FieldDerivation
open scoped Classical
variable {K L E : Type} [Field K] [Field L] [Field E] [Algebra K L] [Algebra K E]
variable {I J B : Type} {x : Bool → L} {v : J → L}

lemma send [IsAlgClosed E] {s : B → L} {t : B → E}
    (h : IsTranscendenceBasis K s) (e : AlgebraicIndependent K t) :
    ∃ φ : L →ₐ[K] E,∀ i,φ (s i)=t i := by
  let f := h.1.aevalEquivField.symm.trans e.aevalEquivField
  have := h.isAlgebraic_field
  obtain ⟨φ,d⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic (E:=L)
    ((adjoin K (Set.range t)).val.comp f.toAlgHom)
  refine ⟨φ,fun i => ?_⟩
  let z := algebraMap (MvPolynomial B K) (FractionRing (MvPolynomial B K)) (MvPolynomial.X i)
  have g := DFunLike.congr_fun d (h.1.aevalEquivField z)
  change φ (h.1.aevalEquivField z) = (f (h.1.aevalEquivField z) : E) at g
  have u : f (h.1.aevalEquivField z)=e.aevalEquivField z :=
    congrArg e.aevalEquivField (h.1.aevalEquivField.symm_apply_apply z)
  rw [u] at g
  simpa only [z,h.1.aevalEquivField_algebraMap_apply_coe,
    e.aevalEquivField_algebraMap_apply_coe,MvPolynomial.aeval_X] using g

#print axioms send
end
end SigmaProjection
