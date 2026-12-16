import SigmaTablesPacket

/-! A full-size family obeying the strict margin has algebraically dependent initial records over the table field. -/

namespace SigmaTables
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
open SigmaSaving (entries Margin initial)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {Q A : ℕ → ℕ → ℕ} {m D k : ℕ}

theorem dependence (mp : 0 < m) (dp : 0 < D)
    (h : ∀ᶠ i in u,Margin m D (N i) (Q i) (A i))
    (a : Broad u N (fun i => entries m (Q i) (A i))) :
    ¬ AlgebraicIndependent (lookup l plain)
      (coords u (fun i => entries m (Q i) (A i))) := by
  intro g
  obtain ⟨K,d,L,_,t⟩ := SigmaSaving.concentration mp dp
  obtain ⟨B,v⟩ := eventually_atTop.1 t
  have w : ∀ᶠ i in u,∀ j,entries m (Q i) (A i) j<N i^6 := by
    filter_upwards [h,l.eventually (eventually_gt_atTop 1)] with i e p
    intro j
    exact (SigmaSaving.entries_cap e.1 j).trans_lt (Nat.pow_lt_pow_right p (by decide))
  obtain ⟨n,b,T,_,f,r,i,c,s⟩ := packet g a w (Ultrafilter.mem_coe.mp h) K d L B
  exact v n b (Q ∘ f) (A ∘ f) (fun t => (r t).2 ▸ (r t).1) i c s

#print axioms dependence
end
end SigmaTables
