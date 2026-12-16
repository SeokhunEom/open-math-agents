import SigmaPowerDifferences
import SigmaHashMain

/-! Use a fixed rational normalization of the relative logarithmic Jacobian, which cancels by the product formula. -/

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

lemma fees (v : Place ℚ) (f : I → ℚ) :
    penalty v f ≤ ∑ i,fee (f i) v := by
  by_cases h : ∀ i, v.abv (f i) = 1
  · rw [penalty_of_unit h]
    exact sum_nonneg fun _ _ => fee_nn ..
  obtain ⟨i,t⟩ := not_forall.mp h
  refine (penalty_le ..).trans ?_
  rw [←fee_eq (v := v) t]
  exact single_le_sum (f := fun j => fee (f j) v) (fun _ _ => fee_nn ..) (mem_univ i)

theorem normalized [Finite T] (F : T → I → ℚ) (D : T → ℚ) {M : ℚ} {P L : ℝ}
    (m : M ≠ 0) (n : ∀ t i,F t i ≠ 0) (g : ∀ t,D t ≠ 0)
    (pick : ∀ v : Place ℚ, ∃ t, arch v P ≤ log (v.abv (M*D t))-penalty v (F t))
    (bound : ∀ sel : Place ℚ → T, ∑ᶠ v : Place ℚ, v.weight *
      (log (v.abv (D (sel v)))-penalty v (F (sel v))) ≤ L) :
    P ≤ L := by
  choose sel hs using pick
  have left := (hasMean_arch (P:=Place ℚ) P).sub (hasMean_log M)
  rw [sub_zero] at left
  have right : HasMean (fun v => log (v.abv (D (sel v)))-penalty v (F (sel v)))
      (∑ᶠ v : Place ℚ, v.weight * (log (v.abv (D (sel v)))-penalty v (F (sel v)))) :=
    ⟨(finiteSupport_log D sel).sub (finiteSupport_penalty n sel),rfl⟩
  refine (left.le right ?_).trans (bound sel)
  intro v
  have w := hs v
  rw [map_mul,Real.log_mul (v.abv.pos m).ne' (v.abv.pos (g _)).ne'] at w
  change arch v P - log (v.abv M) ≤ _
  linarith only [w]

#print axioms fees
#print axioms normalized
end
end SigmaSaving
