import SigmaSavingSample

/-! At any fixed strict margin, a bounded-degree hypersurface contains a fixed positive fraction of every sufficiently large collection of distinct row vectors. -/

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

lemma entries_cap {q a : ℕ → ℕ} (r : Run m M q a) (j : Option (Fin m)) :
    entries m q a j ≤ M^5 := by
  cases j with
  | none => exact r.init.cap
  | some j => exact (r.range j).2.1

theorem concentration (mp : 0 < m) (dp : 0 < D) :
    ∃ K d L : ℕ, 0 < K ∧ ∀ᶠ M : ℕ in atTop,
      ∀ {I : Type} [Fintype I] (q a : I → ℕ → ℕ), (∀ i,Margin m D M (q i) (a i)) →
      Function.Injective (fun i => entries m (q i) (a i)) →
      M^K ≤ (Fintype.card I)^(K+1) →
      ¬ SigmaPaint.Sparse (fun i => entries m (q i) (a i)) d L := by
  have dim : 2 ≤ Fintype.card (Option (Fin m)) := by
    rw [Fintype.card_option,Fintype.card_fin]
    omega
  obtain ⟨n,e⟩ := impossible m dp
  obtain ⟨K,h,w⟩ := SigmaSieveHash.affine_selection none dim 5 (2*D)
  obtain ⟨d,L,t⟩ := w n 2 (by decide)
  refine ⟨K,d,L,h,?_⟩
  filter_upwards [t,eventually_ge_atTop n,eventually_gt_atTop 0] with M f b z
  intro I inst q a r v g sp
  have p := f _ v (fun i => entries_cap (r i).1) g sp
  obtain ⟨s⟩ := sample b z q a r p
  exact e.false s

#print axioms entries_cap
#print axioms concentration
end
end SigmaSaving
