import SigmaJac3Rebase

/-! Identify the plane bracket after changing the first input to the middle cofactor. -/

namespace SigmaJac3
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
variable {u v : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
open SigmaVolume3 (field cube Good Dual Works Rule plot dets)
open SigmaThreeMin (Step)
open SigmaLocal3 (Valid Mode input stage slope price gross score)
open SigmaCorrespondence (phi)
open SigmaBorder (High Scale Order)
open SigmaPlace (prime_nz)
open SigmaExcess (den_eq)
variable {a q r b z c t : ℕ → ℕ} {D : Fin 3 → Partial l} {X : Fin 3 → U u}
variable {x y w Y : U u} {k K : ℕ} {ε α β γ : ℝ}


abbrev across (D : Fin 3 → Partial l) (b : ℕ → ℕ) := first (D 0) (variableAt u b)
abbrev ahead (D : Fin 3 → Partial l) (b : ℕ → ℕ) := second (D 0) (D 1) (variableAt u b)

variable (h : Context a q r b r c z D)
include h


lemma Context.nb : D 0 (variableAt u b)≠0 := by
  rw [h.db]
  exact div_ne_zero (SigmaBorder.no_phi _) (pow_ne_zero _ h.nr)

lemma Context.first_b : across D b (variableAt u b)=1 := by
  rw [across,first_at,inv_mul_cancel₀ h.nb]

lemma Context.second_b : ahead D b (variableAt u b)=0 := by
  rw [ahead,second_at,show SigmaJac3.first (D 0) (variableAt u b) (variableAt u b)=1 from h.first_b,
    mul_one,sub_self]

lemma Context.align (x y : U u) :
    SigmaThird.cut (across D b) (ahead D b) q z x y=bracket r z D x y (variableAt u r) := by
  have f : cube D ![x,y,variableAt u r]=D 0 x * D 1 y-D 1 x * D 0 y := by
    simp [cube,Matrix.det_fin_three,h.dt]
    ring
  have v : phi (variableAt u q)*variableAt u z=vol u r z * D 0 (variableAt u b) := by
    rw [vol,h.db]
    field_simp [h.nr]
  rw [SigmaThird.cut,v,mul_assoc,across,ahead,change h.nb,bracket,jac,f]

#print axioms Context.nb
#print axioms Context.first_b
#print axioms Context.second_b
#print axioms Context.align
end
end SigmaJac3
