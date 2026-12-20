import SigmaJac3Lift
import SigmaJac3Dual

/-! The middle cofactor and the final square multiple are in the same field. -/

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


lemma advance (h : ∀ᶠ i in u,Step (N i) (q i) (a i) (r i) (b i))
    {G : IntermediateField (constants l) (U u)}
    (ha : variableAt u a∈G) (hq : variableAt u q∈G) :
    quad u b r∈G := by
  rw [quad,eq_sub_of_add_eq (SigmaBracketBound.step h)]
  exact sub_mem (mul_mem (add_mem ha (one_mem _))
    (add_mem (add_mem (pow_mem hq 2) hq) (one_mem _))) (one_mem _)

variable (h : Context a q t b r c z D)
include h


lemma Context.mb : variableAt u b∈field l (triple a q t) := by
  obtain ⟨A,Q,_⟩ := initial l a q t
  have p := div_mem (advance h.step A Q) (pow_mem h.mr 2)
  rwa [quad,mul_div_cancel_right₀ _ (pow_ne_zero 2 h.nr)] at p

lemma Context.last : quad u c z∈field l (triple a q t) := advance h.later h.mb h.mr

lemma Context.inside (m : ∀ j,X j∈field l (triple a q t)) (b' : Mode) (j) :
    plot u (table a q t b c z X) b' j∈field l (triple a q t) := by
  rw [lift_stage]
  obtain ⟨A,Q,T⟩ := initial l a q t
  have B := h.mb
  have Z := h.last
  cases b' with
  | base | middle | last => fin_cases j <;> assumption
  | probe => exact m j

#print axioms advance
#print axioms Context.mb
#print axioms Context.last
#print axioms Context.inside
end
end SigmaJac3
