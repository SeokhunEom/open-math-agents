import SigmaFerryCountable

/-! Recover the whole ordered family by induction in its original order, including possible limit ordinals. -/

namespace SigmaFerry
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
variable {u : Ultrafilter ℕ} {M a q r y b : ℕ → ℕ} {l : Tendsto M u atTop}
variable {x z w s : U u} {H E : IntermediateField ℚ (U u)}
variable {D : Derivation ℚ (U u) (U u)} {ε C : ℝ}
open SigmaQuota (line Wins Row slope)
open SigmaLookup (Base)
open SigmaBeam (Observation)
variable {w₀ : ℕ}
open SigmaSequence (desk Fuel Ledger)
open SigmaQuota (Cells primes)
variable {I : Type} [LinearOrder I] [WellFoundedLT I]
variable {Q R A B Y : I → ℕ → ℕ} {S : Set (U u)} {v : ℝ}
open SigmaTri (cl)
open SigmaSequence (stage prescribe Contains)
open SigmaLookup (Short lookup)
variable {c : I → U u} {m k n : ℕ} {X : ℕ → ℕ} {L : ℕ → ℕ}

def spanOf (l : Tendsto M u atTop) (L : ℕ → ℕ) (S T : Set (U u)) :=
  cl (S ∪ (lookup l L : Set (U u)) ∪ T)

lemma recovered (h : Ledger M S A Q R Y B) (p : ∀ i,prescribe u S Q R i (c i))
    (e : ℕ ≃ I) (d : ∀ j,c (e (j+k))∈lookup l L) {T : Set (U u)}
    (w : ∀ i< k,c (e i)∈cl (T ∪ S)) : Contains u A Q R (spanOf l L S T) := by
  have a : S⊆(spanOf l L S T : Set (U u)) :=
    fun _ g => le_acl _ (subset_adjoin ℚ _ (.inl (.inl g)))
  refine h.inside a (acl_acl _) (SigmaSequence.recover (S:=S) (Q':=Q) (R':=R)
    (c:=c) p a (acl_acl _) ?_)
  intro i
  obtain ⟨j,rfl⟩ := e.surjective i
  rcases lt_or_ge j k with b|b
  · refine acl_mono (adjoin.mono _ _ _ ?_) (w j b)
    exact Set.union_subset Set.subset_union_right (Set.subset_union_left.trans Set.subset_union_left)
  have m : c (e j)∈lookup l L := by
    simpa only [Nat.sub_add_cancel b] using d (j-k)
  exact le_acl _ (subset_adjoin ℚ _ (.inl (.inr m)))

#print axioms spanOf
#print axioms recovered
end
end SigmaFerry
