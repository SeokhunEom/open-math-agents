import SigmaOrderedLow

/-! A fixed equation, independent of the window and of the level, under a strict power saving in the initial support. -/

namespace SigmaOrdered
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
open SigmaUltralog (Z N)
open SigmaRank (Run Tag Difference readAt)
open SigmaSaving (starts first initial input output atStep)
variable {I : Type} {D₀ h m M B : ℕ} {q a : ℕ → ℕ}
open MvPolynomial

theorem strict (D₀ m : ℕ) (p : 0 < h) :
    ∃ P : MvPolynomial (Fin (D₀+1)) ℚ, P ≠ 0 ∧ ∃ T : ℕ, ∀ M > T,
      ∀ q a,Low D₀ h m M q a → ∀ t : Tags D₀ m,eval (observe q a t) P = 0 := by
  obtain ⟨f,hf⟩ := exists_surjective_nat (MvPolynomial (Fin (D₀+1)) ℚ)
  let good (i : ℕ) := (range (i+1)).filter (fun j => f j ≠ 0)
  let F (i : ℕ) := ∏ j ∈ good i, f j
  have np (i : ℕ) : F i ≠ 0 :=
    prod_ne_zero_iff.mpr fun _ hj => (mem_filter.mp hj).2
  by_contra! fail
  choose M big q a g t missed using fun i : ℕ => fail (F i) (np i) i
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have tl : Tendsto (fun i : ℕ => i) (u : Filter ℕ) atTop := by
    change Filter.map id (u : Filter ℕ) ≤ (atTop : Filter ℕ)
    rw [Filter.map_id]
    exact Ultrafilter.of_le _
  have tm : Tendsto M u atTop := tendsto_atTop_mono (fun i => (big i).le) tl
  obtain ⟨P,n,e⟩ := along p tm q a g t
  obtain ⟨j,rfl⟩ := hf P
  obtain ⟨i,w,l⟩ := (e.and (tl.eventually (eventually_ge_atTop j))).exists
  have goodj : j ∈ good i := mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le l),n⟩
  apply missed i
  unfold F
  rw [map_prod]
  exact Finset.prod_eq_zero goodj w

#print axioms strict
end
end SigmaOrdered
