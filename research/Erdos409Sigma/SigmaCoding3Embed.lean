import SigmaMatch3Recurrence

/-! Embed the algebraic closure of a triple with fixed images of its coordinates. -/

namespace SigmaCoding3
noncomputable section
open IntermediateField Polynomial Module Finset
open scoped Classical
open SigmaMatch3 (Route Match Types)
open SigmaEncoding (join fixes)
variable {L M : Type} [Field L] [Field M] {F K : Subfield L}
variable {B H : IntermediateField K L} {P : Route F} {u v : ℤ} {n m : ℕ}

abbrev Space (K : Type) [Field K] := FractionRing (MvPolynomial (Fin 3) K)
abbrev Omega (K : Type) [Field K] := AlgebraicClosure (Space K)

def symbol (K : Type) [Field K] (i : (Fin 3)) : Omega K :=
  algebraMap (Space K) (Omega K)
    (algebraMap (MvPolynomial (Fin 3) K) (Space K) (MvPolynomial.X i))

lemma embed (x : (Fin 3) → L) (a : AlgebraicIndependent K x)
    (b : B=(adjoin K (Set.range x)).acl) :
    ∃ f : B →ₐ[K] Omega K,∀ i : (Fin 3),
      ∀ y : B,(y:L)=x i → f y=symbol K i := by
  subst B
  let H := adjoin K (Set.range x)
  let ψ := (IsScalarTower.toAlgHom K (Space K) (Omega K)).comp a.reprField
  obtain ⟨f,k⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic
    (E:=algebraicClosure H L) ψ
  refine ⟨f,?_⟩
  intro i y e
  let d := algebraMap (MvPolynomial (Fin 3) K) (Space K) (MvPolynomial.X i)
  have g : (a.aevalEquivField d : L)=x i := by
    unfold d
    rw [a.aevalEquivField_algebraMap_apply_coe,MvPolynomial.aeval_X]
  have s : (algebraMap H (algebraicClosure H L) (a.aevalEquivField d))=y :=
    Subtype.ext (g.trans e.symm)
  have t := DFunLike.congr_fun k (a.aevalEquivField d)
  change f (algebraMap H (algebraicClosure H L) (a.aevalEquivField d)) =
    algebraMap (Space K) (Omega K) (a.aevalEquivField.symm (a.aevalEquivField d)) at t
  rwa [s,AlgEquiv.symm_apply_apply] at t

#print axioms embed
end
end SigmaCoding3
