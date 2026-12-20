import SigmaJac3Context

/-! Lift the chart coordinates to the rational ultrafield. -/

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


def quad (u : Ultrafilter ℕ) (c z : ℕ → ℕ) :=
  variableAt u c*variableAt u z^2

def firsts (u : Ultrafilter ℕ) (a q t b c z : ℕ → ℕ) (X : Fin 3 → U u) :
    Mode → Fin 3 → U u
  | .base => ![variableAt u a,variableAt u q,variableAt u t]
  | .middle => ![variableAt u b,variableAt u q,variableAt u t]
  | .last => ![quad u c z,variableAt u q,variableAt u t]
  | .probe => X

lemma lift_stage (m : Mode) :
    plot u (table a q t b c z X) m = firsts u a q t b c z X m := by
  funext j
  cases m with
  | base | middle => fin_cases j <;> rfl
  | last =>
    fin_cases j
    · change liftQ u (fun i => (c i:ℚ)*z i^2)=quad u c z
      rw [quad,variableAt,variableAt,←map_pow,←map_mul]
      rfl
    · rfl
    rfl
  | probe => exact mk_rep _

lemma nvol (u : Ultrafilter ℕ) (r z : ℕ → ℕ) :
    variableAt u (fun i => SigmaLocal3.norm (r i) (z i))=vol u r z := by
  unfold vol variableAt SigmaLocal3.norm
  rw [←map_pow,←map_mul]
  apply mk_eq_mk.mpr
  exact .of_forall fun i => by simp

#print axioms lift_stage
#print axioms nvol
end
end SigmaJac3
