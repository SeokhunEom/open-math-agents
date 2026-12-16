import SigmaExtendedRecurrence

/-! Embed the relative algebraic closure of a generic pair into a fixed algebraic closure, fixing the two formal variables. -/

namespace SigmaEncoding
noncomputable section
open IntermediateField Polynomial Module Finset
open scoped Classical
open SigmaExtended (Route Match Types)
open SigmaCorrespondence (Triple asForm asForm_ne put_form)
open SigmaTilt (put)
variable {L M : Type} [Field L] [Field M] {F K : Subfield L}
variable {B H : IntermediateField K L} {P : Route F} {u v : ℤ} {n m : ℕ}

abbrev Plane (K : Type) [Field K] := FractionRing (MvPolynomial Bool K)
abbrev Omega (K : Type) [Field K] := AlgebraicClosure (Plane K)

def symbol (K : Type) [Field K] (i : Bool) : Omega K :=
  algebraMap (Plane K) (Omega K)
    (algebraMap (MvPolynomial Bool K) (Plane K) (MvPolynomial.X i))

lemma embed (x : Bool → L) (a : AlgebraicIndependent K x)
    (b : B=(adjoin K (Set.range x)).acl) :
    ∃ f : B →ₐ[K] Omega K,∀ i : Bool,
      ∀ y : B,(y:L)=x i → f y=symbol K i := by
  subst B
  let H := adjoin K (Set.range x)
  let ψ := (IsScalarTower.toAlgHom K (Plane K) (Omega K)).comp a.reprField
  obtain ⟨f,k⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic
    (E:=algebraicClosure H L) ψ
  refine ⟨f,?_⟩
  intro i y e
  let d := algebraMap (MvPolynomial Bool K) (Plane K) (MvPolynomial.X i)
  have g : (a.aevalEquivField d : L)=x i := by
    unfold d
    rw [a.aevalEquivField_algebraMap_apply_coe,MvPolynomial.aeval_X]
  have s : (algebraMap H (algebraicClosure H L) (a.aevalEquivField d))=y :=
    Subtype.ext (g.trans e.symm)
  have t := DFunLike.congr_fun k (a.aevalEquivField d)
  change f (algebraMap H (algebraicClosure H L) (a.aevalEquivField d)) =
    algebraMap (Plane K) (Omega K) (a.aevalEquivField.symm (a.aevalEquivField d)) at t
  rwa [s,AlgEquiv.symm_apply_apply] at t

#print axioms embed
end
end SigmaEncoding
