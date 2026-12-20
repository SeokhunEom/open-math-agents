import SigmaLocal3Nonzero
import SigmaLocal3Income

/-! Choose between raw and probe coordinates at infinity. -/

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


lemma Valid.probe :
    M*(norm r z:ℚ)*density M a q t w b r c z x y (some .probe) =
    M*y/(∏ j,x j) := by
  change _*_*(y/norm r z / ∏ j,x j)=_
  rw [←mul_div_assoc,mul_assoc,mul_div_cancel₀ _ h.nn]

lemma Valid.real (v : NumberField.InfinitePlace ℚ) :
    ∃ m,score a q t r z x y+log M ≤ log ((Place.inf v).abv
      ((M:ℚ)*norm r z*density M a q t w b r c z x y m)) -
      penalty (.inf v) (row a q t w b c z x m) := by
  have e (m) : penalty (.inf v) (row a q t w b c z x m)=0 :=
    le_antisymm (penalty_le ..) (penalty_nonneg ..)
  have P := h.pm
  have T := h.pt
  have A := h.pa
  have Q := h.pq
  have R : 0<norm r z := Nat.mul_pos (pow_pos h.pr _) h.pz
  unfold score
  rcases le_total (gross a q t r z) (log (y:ℝ) - ∑ j,log (x j:ℝ)) with p|p
  · refine ⟨some .probe,?_⟩
    have Y : (y:ℝ)≠0 := by exact_mod_cast h.ny
    have X : ∀ j,(x j:ℝ)≠0 := fun j => by exact_mod_cast h.nx j
    rw [e,sub_zero,real_log,max_eq_right p,h.probe,Rat.cast_div,Rat.cast_mul,
      Rat.cast_natCast,Rat.cast_prod,Real.log_div (by positivity)
      (prod_ne_zero_iff.mpr fun i _ => X i),Real.log_mul (by positivity) Y,
      Real.log_prod (fun i _ => X i)]
    linarith
  refine ⟨some .base,?_⟩
  rw [e,sub_zero,real_log,max_eq_left p]
  simp only [density,logs,coeff,slope,row,view,stage,Fin.prod_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons,
    Rat.cast_mul,Rat.cast_div,Rat.cast_natCast,Rat.cast_one]
  rw [←mul_div_assoc,mul_one,Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)]
  unfold gross
  linarith

#print axioms Valid.probe
#print axioms Valid.real
end
end SigmaLocal3
