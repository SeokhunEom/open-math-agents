import SigmaLocal3Charts

/-! All coordinates and chart determinants are nonzero. -/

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


lemma Valid.rne (m : Option Mode) (j : Fin 3) : row a q t w b c z x m j≠0 := by
  have A := h.pa
  have Q := h.pq
  have T := h.pt
  have W := h.pw
  have B := h.pb
  have C := h.pc
  have Z := h.pz
  rcases m with _|(_|_|_|_)
  all_goals first | exact h.nx j | (fin_cases j <;> simp [row,view,input,stage,A.ne',Q.ne',T.ne',W.ne',B.ne',C.ne',Z.ne'])

lemma Valid.nn : (norm r z:ℚ)≠0 :=
  Nat.cast_ne_zero.mpr (Nat.mul_pos (pow_pos h.pr 2) h.pz).ne'

lemma Valid.dne (m : Option Mode) : density M a q t w b r c z x y m≠0 := by
  apply div_ne_zero _ (prod_ne_zero_iff.mpr fun j _ => h.rne m j)
  have A := h.pm
  have B := h.pr
  have C := h.pz
  have Y := h.ny
  rcases m with _|(_|_|_|_) <;> simp only [coeff,slope,phi,norm] <;> positivity

lemma Valid.ne (m : Option Mode) :
    (M:ℚ)*norm r z*density M a q t w b r c z x y m≠0 :=
  mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr h.pm.ne') h.nn) (h.dne _)

#print axioms Valid.rne
#print axioms Valid.nn
#print axioms Valid.dne
#print axioms Valid.ne
end
end SigmaLocal3
