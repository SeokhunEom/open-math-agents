import SigmaSavingMean

/-! Combine a column estimate at every finite place with one designated chart at infinity. -/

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
open ArithmeticJacobian
variable {A I J T : Type}
variable [Fintype I] {v : FinPlace ℚ}

def profit (M D : I → ℚ) : ℝ := ∑ i,log ((M i*D i : ℚ):ℝ)

theorem columns [Finite T] (F D : T → I → ℚ) (M : I → ℚ) (o : T) {L : ℝ}
    (m : ∀ i,M i ≠ 0) (n : ∀ t i,F t i ≠ 0) (g : ∀ t i,D t i ≠ 0)
    (pick : ∀ v : FinPlace ℚ, ∃ t, ∀ i,fee (F t i) v.place ≤ log (v.abv (M i*D t i)))
    (bound : ∀ sel : Place ℚ → T, ∑ᶠ v : Place ℚ, v.weight *
      (log (v.abv (∏ i,D (sel v) i))-penalty v (F (sel v))) ≤ L) :
    profit M (D o) ≤ L := by
  have e (t i) := mul_ne_zero (m i) (g t i)
  refine normalized F (fun t => ∏ i,D t i) (M := ∏ i,M i)
    (prod_ne_zero_iff.mpr fun i _ => m i) n
    (fun t => prod_ne_zero_iff.mpr fun i _ => g t i) ?_ bound
  intro p
  cases p with
  | inf v =>
    refine ⟨o,?_⟩
    have h : penalty (.inf v) (F o) = 0 := le_antisymm (penalty_le ..) (penalty_nonneg ..)
    rw [h,sub_zero,arch_eq (by exact (show (Place.inf v).IsInf from rfl)),
      SigmaSum.real_log,←prod_mul_distrib,Rat.cast_prod,Real.log_prod]
    · exact le_rfl
    exact fun i _ => Rat.cast_ne_zero.mpr (e o i)
  | fin v =>
    obtain ⟨t,h⟩ := pick v
    refine ⟨t,?_⟩
    rw [arch_eq_zero (by exact (show ¬(Place.fin v).IsInf from by intro k; cases k)),
      sub_nonneg,←prod_mul_distrib,Place.abv_fin,map_prod,Real.log_prod]
    · exact (fees _ _).trans (sum_le_sum fun i _ => h i)
    exact fun i _ => (v.abv.pos (e t i)).ne'

#print axioms columns
end
end SigmaSaving
