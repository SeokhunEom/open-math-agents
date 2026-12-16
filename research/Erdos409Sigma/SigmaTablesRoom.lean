import SigmaTablesViolation

/-! If the two cofactors have product at most N cubed, the strict two-step margin holds with exponent two. -/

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
open SigmaGenericPair (pair)
open SigmaOrbit (boundedHeight)
open SigmaThreeMin (Step)

lemma low_product {n : ℕ} {a q : ℕ → ℕ} (d : 256≤n) (h : SigmaSieve.Chain n 2 a q)
    (p : a 0*a 1 ≤ n^3) : Margin 2 2 n q a := by
  have y := (h.1 2 (by decide)).2.2.2.2.2.2.1.le
  have t := (grows h (by decide : 0<1) (by decide)).le
  refine ⟨SigmaSaving.chain_run (by decide) d h,?_⟩
  rw [Fin.prod_univ_two]
  change (a 0*q 0^2)^2*n ≤ (n*q 0*(q 1*q 2))^2
  calc
    _ ≤ (a 0*q 0^2)*(a 1*q 1^2)*n := by
      rw [sq (a 0*q 0^2)]
      gcongr
    _ = (a 0*a 1)*(q 0*q 1)^2*n := by ring
    _ ≤ n^3*(q 0*q 1)^2*n := by gcongr
    _ = (n*q 0*(q 1*n))^2 := by ring
    _ ≤ _ := by gcongr

lemma step {n : ℕ} {a q : ℕ → ℕ} (h : SigmaSieve.Chain n 2 a q) :
    Step n (q 0) (a 0) (q 1) (a 1) := by
  obtain ⟨pa,pq,_,_,_,la,lq,c⟩ := h.1 0 (by decide)
  obtain ⟨pb,pr,_,_,_,lb,lr,d⟩ := h.1 1 (by decide)
  exact ⟨⟨pq,pa,lq,la,c⟩,⟨pr,pb,lr,lb,d⟩,h.2 0 (by decide)⟩

lemma room {x : ℕ → ℕ} (p : ∀ᶠ i in u,0<x i)
    (b : boundedHeight l (rate N) (variableAt u x)) :
    ∀ᶠ i in u,x i^2 ≤ N i^3 := by
  have h := fits_mk.mp b.2
  filter_upwards [p,h (1/2) (by norm_num),l.eventually (eventually_gt_atTop 0)]
    with i hi v pn
  rw [log_nat hi.ne',rate] at v
  suffices w : (x i:ℝ)^2 ≤ (N i:ℝ)^3 by exact_mod_cast w
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_pow,Real.log_pow]
  push_cast
  linarith

#print axioms low_product
#print axioms step
#print axioms room
end
end SigmaTables
