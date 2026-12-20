import SigmaBridgeConcentration

/-! A broad sample of mixed paths cannot have three independent coordinates. -/

namespace SigmaBridge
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
open ArithmeticJacobian
open SigmaSaving (Axis join rat multipliers balance shared large_unit swap_root profit columns
  root_dual prime_dual front blocks slopes_det diag roots)
open SigmaTall (Chart point factor Cell)
open SigmaUltralog (Z)
open SigmaTables (constants plain input Broad coords Surface)
open SigmaOrbit (boundedHeight)
open SigmaGenericPair (pair)
variable {p : ℕ → Path} {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}

lemma positive {M : ℕ} {p : Path} (h : Fit M p) (i : Option (Fin 2)) : 0< entry p i := by
  rcases i with _|j
  · exact h.first
  fin_cases j
  · exact h.root
  exact h.next.xp

lemma dependence (l : Tendsto N u atTop) (h : ∀ᶠ i in u,Fit (N i) (p i))
    (w : Broad u N (entry ∘ p)) :
    ¬AlgebraicIndependent (constants l) (coords u (entry ∘ p)) := by
  intro a
  have g := SigmaTables.arbitrary a (by
    intro j
    apply mk_mem_bddHeight.mpr
    refine ⟨(8:ℕ),?_⟩
    filter_upwards [h] with i e
    change height (entry (p i) j:ℚ) ≤ ((8:ℕ):ℝ)*log (N i)
    rw [log_nat (positive e j).ne',←Real.log_pow,←Nat.cast_pow]
    exact log_le_nat (positive e j) (e.cap j))
  obtain ⟨K,d,L,_,t⟩ := concentration
  obtain ⟨B,v⟩ := eventually_atTop.1 t
  have r : ∀ᶠ i in u,∀ j,(entry ∘ p) i j< N i^9 := by
    filter_upwards [h,l.eventually (eventually_gt_atTop 1)] with i e b
    intro j
    exact (e.cap j).trans_lt (Nat.pow_lt_pow_right b (by decide))
  obtain ⟨n,b,T,_,f,y,i,c,s⟩ := SigmaTables.packet g w r (Ultrafilter.mem_coe.mp h) K d L B
  exact v n b (p ∘ f) (fun t => (y t).2 ▸ (y t).1) i c s

#print axioms positive
#print axioms dependence
end
end SigmaBridge
