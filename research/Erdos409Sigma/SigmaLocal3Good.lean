import SigmaLocal3Finite
import SigmaLocal3Real

/-! Verify the local estimate at every place for the normalized three-dimensional Jacobian. -/

namespace SigmaLocal3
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
open SigmaTables (Broad plain coords constants Partial)
open SigmaLookup (Small)
open SigmaPaint (Sparse)
open SigmaDouble (Band fiber_packet relabel)
open ArithmeticJacobian SigmaSum
open SigmaSaving (rat)
open SigmaThreeMin (phi)
open SigmaVolume3 (Good Profit view coeff logs)
variable {n M a q b r c z t w : ℕ} {x : Fin 3 → ℚ} {y : ℚ} {v : FinPlace ℚ}


variable (h : Valid M a q t w b r c z x y)
include h


lemma Valid.good : Good M w (input a q t) (stage a q t b c z x) (slope q r z y)
    (price M a q t r z x y) := by
  refine ⟨h.rne,h.dne,gain M a q t r z x y,mean,fun v => ?_⟩
  have n : M*(norm r z:ℚ)≠0 := mul_ne_zero (Nat.cast_ne_zero.mpr h.pm.ne') h.nn
  suffices ∃ m,localDen (M*y) v-2*(∑ j,localDen (x j) v)+
      arch v (score a q t r z x y+log M) ≤
      log (v.abv (M*(norm r z:ℚ)*density M a q t w b r c z x y m)) -
        penalty v (row a q t w b c z x m) by
    obtain ⟨m,s⟩ := this
    rw [map_mul,Real.log_mul (v.abv.pos n).ne' (v.abv.pos (h.dne m)).ne'] at s
    refine ⟨m,?_⟩
    change gain _ _ _ _ _ _ _ _ v ≤ log (v.abv (density M a q t w b r c z x y m)) -
      penalty v (row a q t w b c z x m)
    unfold gain
    linarith only [s]
  cases v with
  | inf v =>
    simp only [localDen,sum_const_zero,mul_zero,sub_zero,zero_add]
    rw [arch_eq (by exact (show (Place.inf v).IsInf from rfl))]
    exact h.real v
  | fin v =>
    have f : ¬(Place.fin v).IsInf := by intro e; cases e
    rw [arch_eq_zero f,add_zero]
    change ∃ m,localDen (M*y) v.place-2*(∑ j,localDen (x j) v.place) ≤ _
    rw [show localDen (M*y) v.place-2*(∑ j,localDen (x j) v.place) =
      earn x (M*y) v.place by rw [earn,arch_eq_zero (by exact f),add_zero]]
    rcases lt_or_ge 0 (earn x (M*y) v.place) with p|p
    · refine ⟨some .probe,test h.nx (h.ne (some .probe)) ?_ _ p⟩
      rw [h.probe,div_mul_cancel₀ _ (prod_ne_zero_iff.mpr fun i _ => h.nx i)]
    obtain ⟨m,e⟩ := h.finite v
    exact ⟨m,p.trans e⟩

#print axioms Valid.good
end
end SigmaLocal3
