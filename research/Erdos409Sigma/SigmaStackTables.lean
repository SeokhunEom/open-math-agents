import SigmaStackSamples

/-! Subpower conditional lists for each fixed row remain subpower after stacking. -/

namespace SigmaStack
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
open SigmaLinear hiding rational
variable {u v : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
open SigmaTables (constants plain)
open SigmaWidePath (Tables)
open SigmaGenericPair (pair)
open SigmaSharp (belongs)
open SigmaPackBox (Low Fit width controlled)
open SigmaThreeMin (Step)
open SigmaBorder (High Scale Order)
open SigmaShortRank (pool)
variable {I J : Type} {d k m n : ℕ} {f g h : ℕ → U u} {r : ℕ → ℕ → ℚ}
variable {a q b c z w : ℕ → ℕ → ℕ}
variable {x y t : U u} {W : Submodule (constants l) (U u)}
variable (p : Stack u v)
include p

lemma all_rows {P : ℕ → Prop} (h : (∀ᶠ n in v,P n)) :
    ∃ j,∀ᶠ i in u,P (Nat.pair j i) := by
  by_contra! e
  have t : ∀ᶠ n in v,¬P n := p _ (.of_forall e)
  obtain ⟨_,a,b⟩ := (h.and t).exists
  exact b a

lemma Stack.small {J : Type} {c : ℕ → ℕ → J} (l : Tendsto N u atTop)
    (a : ∀ j, Small u N plain (c j)) : Small v (size N) plain (gather c) := by
  intro k
  choose C h d using fun j => a j (k*2)
  let V (n : ℕ) := (range (Nat.log 2 n+1)).filter fun j => (C j n ()).card^(k*2)≤n
  refine ⟨fun n _ => (V n).biUnion fun j => C j n (),?_,?_⟩
  · filter_upwards [SigmaTables.log_tables 1 0 (k*2),eventually_gt_atTop 0] with n b m
    intro _
    apply SigmaShortRank.join_lists _ _ _ (fun j h => (mem_filter.mp h).2) m
    apply (Nat.pow_le_pow_left (card_filter_le _ _) _).trans
    simpa using b
  apply p
  refine .of_forall fun j => ?_
  filter_upwards [l.eventually (eventually_ge_atTop (2^j)),l.eventually (h j),d j]
    with i s b f
  simp only [gather_pair,size]
  exact mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨mem_range.mpr
    (Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by decide) s)),b ()⟩,f⟩

#print axioms all_rows
#print axioms Stack.small
end
end SigmaStack
