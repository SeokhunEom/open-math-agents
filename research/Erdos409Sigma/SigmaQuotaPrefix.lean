import SigmaQuotaSubstitute

/-! The prior field of each row and the field with its new coordinate are triangular in that order. -/

namespace SigmaQuota
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta hiding ratio
open scoped Classical
open ArithmeticJacobian
open SigmaUltralog hiding source
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank (cross cast_cross ord_strict unit_of unit_nat fee_bound ld at_fixed
  ld_div ld_pow profit ord_prod select_bound)
open SigmaTall (PowerPart exists_part switch_val)
open SigmaPlace SigmaVolumeTest
open SigmaSpin (Vanishes local_unit)
open SigmaLocalization (valuation)
open SigmaLookup (rate rate_top)
open SigmaContact (source output G)
open SigmaIncline (Admits Mode local_price lift_options point ratio Split earn)
open SigmaPitch (enlarge Pays)
open SigmaEcho (Response Low Control Data Motion)
open IntermediateField
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaTri (cl prior)
open SigmaVolumeModel (Hull Coordinates)
open Finset
variable {u : Ultrafilter ℕ} {M : ℕ → ℕ} {l : Tendsto M u atTop}
variable {I A : Type} [LinearOrder I]
variable {z : A → U u} {x c : I → U u} {f : I → Slot → U u}
variable {D : A ⊕ I → Derivation ℚ (U u) (U u)}
variable {Q R B Y P : I → ℕ → ℕ} {ε δ C : ℝ}

def earlier (z : A → U u) (x : I → U u) (i : I) := adjoin ℚ (prior z x i)

def fieldAt (z : A → U u) (x : I → U u) (i : I) := line (earlier z x i) (x i)

lemma after {j i : I} (e : j< i) : fieldAt z x j≤(earlier z x i).acl := by
  apply acl_mono
  apply adjoinSet_le_iff.mpr
  refine ⟨adjoin.mono ℚ _ _ ?_,Set.singleton_subset_iff.mpr
    (subset_adjoin ℚ _ (.inr ⟨j,e,rfl⟩))⟩
  rintro _ (t|⟨k,h,rfl⟩)
  · exact .inl t
  exact .inr ⟨k,lt_trans h e,rfl⟩

lemma inside (i : I) : fieldAt z x i≤ Hull (Sum.elim z x) := by
  apply acl_mono
  apply adjoinSet_le_iff.mpr
  refine ⟨adjoin.mono ℚ _ _ ?_,Set.singleton_subset_iff.mpr
    (subset_adjoin ℚ _ ⟨.inr i,rfl⟩)⟩
  rintro _ (⟨j,rfl⟩|⟨k,_,rfl⟩)
  · exact ⟨.inl j,rfl⟩
  exact ⟨.inr k,rfl⟩

lemma preceding (ax : Coordinates (Sum.elim z x) D) (i : I) :
    ∀ t∈earlier z x i,D (.inr i) t=0 := by
  intro t ht
  apply deriv_zero_of_isAlgebraic_adjoin (mem_acl.mp (le_acl _ ht))
  rintro _ (⟨k,rfl⟩|⟨k,h,rfl⟩)
  · simpa only [Sum.elim_inl,reduceCtorEq,↓reduceIte] using ax.dual (.inr i) (.inl k)
  have e : i≠k := (show k< i from h).ne'
  simpa only [Sum.elim_inr,Sum.inr.injEq,e,↓reduceIte] using ax.dual (.inr i) (.inr k)

#print axioms earlier
#print axioms fieldAt
#print axioms after
#print axioms inside
#print axioms preceding
end
end SigmaQuota
