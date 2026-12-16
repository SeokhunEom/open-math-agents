import SigmaDoubleShared
import SigmaNearAll

/-! Choose a separate chart for each row at the same place. -/

namespace SigmaDouble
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
open ArithmeticJacobian SigmaSum
open SigmaThreeMin (Step phi)
variable {n M a q b r w k K : ℕ} {x y z : ℚ} {v : FinPlace ℚ}
variable {F I A : Type} [Field F] [Fintype I] [Fintype A]

lemma combine {s : A → ℕ} (hs : ∀ j,0<s j)
    (f : I → Mode → Fin 2 → ℚ) (g : I → Mode → ℚ) (p : I → Place ℚ → ℝ)
    (ng : ∀ i t,g i t ≠ 0)
    (h : ∀ i v,∃ t,p i v ≤ log (v.abv (g i t)) - penalty v (f i t)) (v : Place ℚ) :
    ∃ t,(∑ i,p i v) - arch v (expense s) ≤
      log (v.abv (volume (fun j => (s j:ℚ)) g t)) -
        penalty v (join (fun j => (s j:ℚ)) f t) := by
  choose t e using fun i => h i v
  have hp := shared_price hs v
  have a := sum_le_sum (s:=univ) (fun i _ => e i)
  rw [sum_sub_distrib] at a
  let Y := fun i => f i (t i)
  have q := (SigmaNear.split_price v (fun j => (s j:ℚ)) (fun j : I × Fin 2 => Y j.1 j.2)).trans
    (add_le_add le_rfl (prod_price v Y))
  have u : v.abv (∏ j,(s j:ℚ))⁻¹ ≠ 0 := (v.abv.pos (inv_ne_zero (prod_ne_zero_iff.mpr
    (fun j _ => (Nat.cast_ne_zero (R:=ℚ)).mpr (hs j).ne')))).ne'
  have r : v.abv (∏ i,g i (t i)) ≠ 0 := (v.abv.pos (prod_ne_zero_iff.mpr (fun i _ => ng i (t i)))).ne'
  refine ⟨t,?_⟩
  rw [volume,map_mul,Real.log_mul u r,map_prod v.abv (fun i => g i (t i)),
    Real.log_prod (fun i _ => (v.abv.pos (ng i (t i))).ne')]
  unfold join
  unfold Y at q
  linarith only [hp,a,q]

#print axioms combine
end
end SigmaDouble
