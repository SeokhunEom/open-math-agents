import SigmaDoubleExpense

/-! Compare two derivations along an embedding on an algebraic closure of finitely many parameters. -/

namespace SigmaDouble
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open Module KaehlerDifferential SigmaVojta IntermediateField
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaVolumeTest SigmaLookup SigmaDenominators
open SigmaVolumeModel
open SigmaRelativeBudget
open SigmaIntersection SigmaTripleCharts SigmaDense
open SigmaGenericPair (variableAt)
open SigmaCopies (pull pull_at)
variable {A I F E : Type} [Field F] [CharZero F] [Field E] [CharZero E]
variable {s : A → F} {d : Columns A I → Derivation ℚ F F} {a q : I → F}
variable {T : Set E} {P Q : Derivation ℚ E E} {X Y Z R : E}
variable {i j : I} {k : Fin 2} {φ : E →+* F}

abbrev closureOf (T : Set E) := (adjoin ℚ T).acl

lemma mapped (φ : E →+* F) (h : X ∈ closureOf T) :
    φ X ∈ closureOf (φ '' T) := by
  change φ X ∈ closureOf (φ.toRatAlgHom '' T)
  rw [closureOf,←adjoin_map]
  exact (map_mem_acl φ.toRatAlgHom).mpr h

lemma contains (φ : E →+* F) (h : X ∈ closureOf T) {v : I → F}
    (g : ∀ c∈T,φ c ∈ Hull v) : φ X ∈ Hull v := by
  have hm : closureOf (φ '' T) ≤ Hull v := by
    unfold Hull closureOf
    rw [←acl_acl (adjoin ℚ (Set.range v))]
    apply acl_mono
    apply adjoin_le_iff.mpr
    rintro _ ⟨c,e,rfl⟩
    exact g c e
  exact hm (mapped φ h)

lemma commute (φ : E →+* F) (D : Derivation ℚ F F) (P : Derivation ℚ E E)
    (h : X ∈ closureOf T) (p : ∀ c∈T,D (φ c)=φ (P c)) :
    D (φ X)=φ (P X) := by
  obtain ⟨L,m⟩ := SigmaSharedFrame.extend φ P
  rw [←m]
  apply deriv_eq_of_isAlgebraic_adjoin (mem_acl.mp (mapped φ h))
  rintro _ ⟨c,e,rfl⟩
  exact (p _ e).trans (m _).symm

lemma fixed (φ : E →+* F) (D : Derivation ℚ F F)
    (h : X ∈ closureOf T) (p : ∀ c∈T,D (φ c)=0) : D (φ X)=0 := by
  apply deriv_zero_of_isAlgebraic_adjoin (mem_acl.mp (mapped φ h))
  rintro _ ⟨c,e,rfl⟩
  exact p c e

#print axioms mapped
#print axioms contains
#print axioms commute
#print axioms fixed
end
end SigmaDouble
