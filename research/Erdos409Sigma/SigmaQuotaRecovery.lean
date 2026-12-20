import SigmaQuotaReplace

/-! Replacing generators one at a time preserves the entire algebraic closure. -/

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

variable [Finite I]

omit [Finite I] in
lemma step_eq (i : I) (e : line (earlier z x i) (c i)=fieldAt z x i)
    (k : IntermediateField ℚ (U u)) (h : k.acl=k) (p : earlier z x i≤ k) (a : c i∈k) :
    x i∈k := by
  have t := acl_mono (adjoinSet_le_iff.mpr ⟨p,Set.singleton_subset_iff.mpr a⟩)
  rw [h] at t
  have m : x i∈fieldAt z x i := enters _ _
  rw [←e] at m
  exact t m

lemma restore (h : ∀ i,line (earlier z x i) (c i)=fieldAt z x i) :
    Hull (Sum.elim z c) = Hull (Sum.elim z x) := by
  have common (i : I) : c i∈Hull (Sum.elim z x) := by
    apply inside i
    rw [←h i]
    exact enters _ _
  have back (i : I) : x i∈Hull (Sum.elim z c) := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      apply step_eq i (h i) _ (acl_acl _ ) _ (SigmaVolumeModel.axis (Sum.elim z c) (.inr i))
      apply adjoin_le_iff.mpr
      rintro _ (⟨j,rfl⟩|⟨j,e,rfl⟩)
      · exact SigmaVolumeModel.axis (Sum.elim z c) (.inl j)
      exact ih j e
  have t (v w : I → U u) (r : ∀ i,v i∈Hull (Sum.elim z w)) :
      Hull (Sum.elim z v)≤ Hull (Sum.elim z w) := by
    have m : adjoin ℚ (Set.range (Sum.elim z v))≤ Hull (Sum.elim z w) := by
      apply adjoin_le_iff.mpr
      rintro _ ⟨(j|i),rfl⟩
      · exact SigmaVolumeModel.axis (Sum.elim z w) (.inl j)
      exact r i
    exact (acl_mono m).trans (acl_acl _).le
  exact le_antisymm (t _ _ common) (t _ _ back)

#print axioms step_eq
#print axioms restore
end
end SigmaQuota
