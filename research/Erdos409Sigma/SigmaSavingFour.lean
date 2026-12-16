import SigmaSavingRange

/-! A moving polynomial of bounded degree contains a positive fraction of any sufficiently large set of distinct four-transition vectors at the original height cap. -/

namespace SigmaSaving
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
open SigmaUltralog (N Z N_add N_mul)
open SigmaRank (nextVal Run)
variable {u : Ultrafilter ℕ} {A I R : Type} {m : ℕ}
open SigmaPaint (Sparse)
open SigmaSieveHash (Hashed)
variable {M K D n : ℕ}
open SigmaSieve (Chain)
open MvPolynomial
open SigmaPaint (point)

lemma capture [Fintype I] {d L : ℕ} {x : I → Option (Fin m) → ℕ}
    (h : ¬ SigmaPaint.Sparse x d L) :
    ∃ p : MvPolynomial (Option (Fin m)) ℚ, p ≠ 0 ∧ p ∈ restrictDegree _ ℚ d ∧
      Fintype.card I < L * (univ.filter fun i => aeval (point (x i)) p = 0).card := by
  unfold SigmaPaint.Sparse at h
  push Not at h
  obtain ⟨p,d,n,e⟩ := h
  exact ⟨p,n,d,e⟩

theorem four_transitions :
    ∃ K d L : ℕ, 0 < K ∧ 0 < L ∧ ∀ᶠ M : ℕ in atTop,
      ∀ {I : Type} [Fintype I] (q a : I → ℕ → ℕ),
        (∀ i,Chain M 4 (a i) (q i)) →
        Function.Injective (fun i => entries 4 (q i) (a i)) →
        M^K ≤ (Fintype.card I)^(K+1) →
        ∃ p : MvPolynomial (Option (Fin 4)) ℚ, p ≠ 0 ∧ p ∈ restrictDegree _ ℚ d ∧
          Fintype.card I < L *
            (univ.filter fun i => aeval (point (entries 4 (q i) (a i))) p = 0).card := by
  obtain ⟨K,d,L,k,t⟩ := concentration (m:=4) (D:=1) (by decide) (by decide)
  refine ⟨K,d,L+1,k,Nat.succ_pos _,?_⟩
  filter_upwards [t,eventually_ge_atTop 256] with M f h
  intro I inst q a e i g
  obtain ⟨p,v,b,w⟩ := capture (f q a (fun j => four h (e j)) i g)
  exact ⟨p,v,b,w.trans_le (Nat.mul_le_mul_right _ (Nat.le_succ L))⟩

#print axioms capture
#print axioms four_transitions
end
end SigmaSaving
