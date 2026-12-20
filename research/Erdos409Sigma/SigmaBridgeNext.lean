import SigmaBridgeLocal

/-! Price the second transition at the eighth-power cap. -/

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
open SigmaUltralog (Z N)
variable {A I K : Type} [Field K] {v : FinPlace ℚ}
variable {M Q X g q a y b : ℕ}

lemma keep_cell (e : Cell width M q a y b) (v : FinPlace ℚ) :
    ∃ c : Chart width, fee (point (q:ℚ) a c) v.place ≤
      log (v.abv ((q*y:ℚ)*(factor (q:ℚ) a c/q))) := by
  obtain ⟨c,h⟩ := e.price v
  refine ⟨c,?_⟩
  have t : (q:ℚ) ≠ 0 := by exact_mod_cast e.px.ne_zero
  have r : (q*y:ℚ)*(factor (q:ℚ) a c/q) =
      (y:ℚ)*factor (q:ℚ) a c := by field_simp
  rw [r,map_mul,Real.log_mul (v.abv.pos (show (y:ℚ) ≠ 0 by exact_mod_cast e.py.ne_zero)).ne'
    (v.abv.pos (e.factor_ne c)).ne']
  rw [SigmaTall.Pays,ord,Int.cast_natCast] at h
  linarith only [h]

lemma swap_cell (m : 0 < Q) (s : Q ≤ M) (h : 0 < ord v Q) (e : Cell width M q a y b) :
    fee (q:ℚ) v.place ≤ log (v.abv ((q*y:ℚ)*(1/q))) := by
  have t : (q:ℚ) ≠ 0 := by exact_mod_cast e.px.ne_zero
  have r : (q*y:ℚ)*(1/q) = y := by field_simp
  rw [r,fee_zero (v := v.place) (large_unit m h e.px (s.trans_lt e.low)),
    large_unit m h e.py (s.trans_lt e.high),Real.log_one]

#print axioms keep_cell
#print axioms swap_cell
end
end SigmaBridge
