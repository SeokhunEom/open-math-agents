import SigmaTriContradiction
import SigmaCopiesAll

/-! A state algebraic over all earlier axes has zero derivative along the current and all later axes. -/

namespace SigmaTri
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open Finset SigmaRank
open SigmaVolumeModel SigmaVolumeTest SigmaSum
open IntermediateField
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaCopies (pull pull_at)
variable {I H F E : Type} [Field F] [CharZero F] [Field E] [CharZero E] {m : ℕ}

abbrev cl (T : Set F) := (adjoin ℚ T).acl

def prior [Preorder I] (R : H → F) (X : I → F) (i : I) :=
  Set.range R ∪ X '' Set.Iio i

variable [LinearOrder I] {R : H → F} {X a : I → F} {D : H ⊕ I → Derivation ℚ F F}

lemma contained (p : ∀ i,a i*X i^2 ∈ cl (prior R X i)) (n : ∀ i,X i≠0) (i) :
    a i∈Hull (Sum.elim R X) := by
  have t : cl (prior R X i) ≤ Hull (Sum.elim R X) := by
    apply acl_mono
    apply adjoin.mono
    rintro _ (⟨j,rfl⟩|⟨j,_,rfl⟩)
    · exact ⟨.inl j,rfl⟩
    exact ⟨.inr j,rfl⟩
  have q : X i∈Hull (Sum.elim R X) := axis (Sum.elim R X) (.inr i)
  rw [←mul_div_cancel_right₀ (a i) (pow_ne_zero 2 (n i))]
  exact
    (Hull (Sum.elim R X)).div_mem (t (p i)) (by rw [pow_two]; exact (Hull (Sum.elim R X)).mul_mem q q)

lemma zero (ax : Coordinates (Sum.elim R X) D)
    (p : ∀ i,a i*X i^2 ∈ cl (prior R X i)) (i j : I) (o : j ≤ i) :
    D (.inr i) (a j*X j^2)=0 := by
  apply deriv_zero_of_isAlgebraic_adjoin (mem_acl.mp (p j))
  rintro _ (⟨k,rfl⟩|⟨k,h,rfl⟩)
  · simpa only [Sum.elim_inl,reduceCtorEq,↓reduceIte] using ax.dual (.inr i) (.inl k)
  have e : i ≠ k := (lt_of_lt_of_le h o).ne'
  simpa only [Sum.elim_inr,Sum.inr.injEq,e,↓reduceIte] using ax.dual (.inr i) (.inr k)

#print axioms contained
#print axioms zero
end
end SigmaTri
