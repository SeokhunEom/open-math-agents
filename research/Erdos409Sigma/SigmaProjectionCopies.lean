import SigmaProjectionLift

/-! Take independent copies in a single algebraically closed field. -/

namespace SigmaProjection
noncomputable section
open Filter Finset IntermediateField Module OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Transcendence.FieldDerivation
open scoped Classical
variable {K L E : Type} [Field K] [Field L] [Field E] [Algebra K L] [Algebra K E]
variable {I J B : Type} {x : Bool → L} {v : J → L}

theorem copies (I : Type) (h : AlgebraicIndependent K x) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra K E) (φ : I → L →ₐ[K] E),
      AlgebraicIndependent K (fun t : I × Bool => φ t.1 (x t.2)) := by
  obtain ⟨S,b,e⟩ := exists_isTranscendenceBasis_superset h.to_subtype_range
  let k : Bool → S := fun i => ⟨x i,b ⟨i,rfl⟩⟩
  let R := MvPolynomial (I × S) K
  let F := FractionRing R
  let D := AlgebraicClosure F
  let r := IsScalarTower.toAlgHom K R F
  let y : I × S → D := (IsScalarTower.toAlgHom K F D) ∘ r ∘ MvPolynomial.X
  have a : AlgebraicIndependent K y := ((MvPolynomial.algebraicIndependent_X (I × S) K).map'
    (show Function.Injective r from IsFractionRing.injective R F)).map'
      (IsScalarTower.toAlgHom K F D).injective
  choose φ g using fun i : I => send e (a.comp (Prod.mk i) (by intro x y h;exact (Prod.mk.inj h).2))
  refine ⟨D,inferInstance,inferInstance,φ,?_⟩
  have c : Function.Injective k := fun _ _ he => h.injective (congrArg Subtype.val he)
  have m : (fun t : I × Bool => φ t.1 (x t.2))=y ∘ Prod.map id k :=
    funext fun t => g t.1 (k t.2)
  rw [m]
  exact a.comp _ (Function.injective_id.prodMap c)

#print axioms copies
end
end SigmaProjection
