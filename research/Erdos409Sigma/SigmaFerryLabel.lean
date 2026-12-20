import SigmaFerryEnumerate
import SigmaFerryCoordinates
import SigmaFerryRecover

/-! One label and a finite subset of the actual primes suffice for every balanced well-ordered family. -/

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

theorem finite_rank (h : Ledger M S A Q R Y B) (g : Fuel l S v)
    (t : (Base l : Set (U u))⊆S) (m : ℕ) :
    ∃ (T : Set (U u)) (L : ℕ → ℕ),T.Finite ∧ T⊆Set.range (primes u Q) ∧
      Short (m+1) u M L ∧ Contains u A Q R (spanOf l L S T) := by
  have : Countable I := all g t h
  cases finite_or_infinite I with
  | inl fin =>
    refine ⟨_,fun _ => 0,Set.finite_range (primes u Q),Set.Subset.rfl,?_,?_⟩
    · refine ⟨fun _ => {0},?_,.of_forall fun _ => Finset.mem_singleton_self _⟩
      exact (eventually_ge_atTop 1).mono fun _ e => by simpa using e
    exact h.inside (fun _ b => le_acl _ (subset_adjoin ℚ _ (.inl (.inl b))))
      (acl_acl _) (fun i => le_acl _ (subset_adjoin ℚ _ (.inr ⟨i,rfl⟩)))
  | inr inf =>
    obtain ⟨e⟩ := nonempty_equiv_of_countable (α:=ℕ) (β:=I)
    obtain ⟨c,k,L,p,b,w⟩ := enumerate h g e m
    obtain ⟨T,d,n,a⟩ := parameters p e k
    exact ⟨T,L,d,n,b,recovered h p e w a⟩

theorem recover_all (l : Tendsto M u atTop) (b : ∀ᶠ j in u,0< X j ∧ X j≤ M j^n)
    (h : Ledger M (insert (N u X) (Base l : Set (U u))) A Q R Y B) (m : ℕ) :
    ∃ (T : Set (U u)) (L : ℕ → ℕ),T.Finite ∧ T⊆Set.range (primes u Q) ∧
      Short (m+1) u M L ∧ Contains u A Q R
      (cl (insert (N u X) ((lookup l L : Set (U u)) ∪ T))) := by
  obtain ⟨T,L,j,k,e,p⟩ := finite_rank h (SigmaSequence.seed l b) (Set.subset_insert _ _) m
  have inc : (Base l:Set (U u)) ⊆ (lookup l L:Set (U u)) :=
    fun x e => (lookup l L).algebraMap_mem (⟨x,e⟩ : Base l)
  unfold spanOf at p
  rw [Set.insert_union,Set.union_eq_self_of_subset_left inc,Set.insert_union] at p
  exact ⟨T,L,j,k,e,p⟩

#print axioms finite_rank
#print axioms recover_all
end
end SigmaFerry
