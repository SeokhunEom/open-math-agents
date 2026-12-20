import SigmaFerryCountable

/-! Each finite collection of exceptional replacements uses only finitely many actual primes. -/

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

omit [WellFoundedLT I] in
lemma parameters (p : ∀ i,prescribe u S Q R i (c i)) (e : ℕ ≃ I) (k : ℕ) :
    ∃ T : Set (U u), T.Finite ∧ T⊆Set.range (primes u Q) ∧
      ∀ i< k,c (e i)∈cl (T ∪ S) := by
  have a (i : Fin k) : c (e i)∈cl (Set.range (primes u Q) ∪ S) := by
    have b : c (e i)∈stage S (primes u Q) (e i) := by
      rw [stage,←(p _).2.2.1]
      exact SigmaQuota.enters _ _
    rw [SigmaSequence.at_set] at b
    rw [Set.union_comm]
    refine acl_mono (adjoin.mono _ _ _ (Set.union_subset_union_right _ ?_)) b
    rintro _ (⟨j,_,rfl⟩|rfl)
    · exact ⟨j,rfl⟩
    exact ⟨_,rfl⟩
  obtain ⟨T,d,n,y⟩ := SigmaSequence.batch (X:=fun i : Fin k => c (e i))
    (L:=fun _ => S) a
  exact ⟨T,d,n,fun i h => y ⟨i,h⟩⟩

#print axioms parameters
end
end SigmaFerry
