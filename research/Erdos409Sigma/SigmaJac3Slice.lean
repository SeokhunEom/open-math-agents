import SigmaJac3Partials
import SigmaJac3Align

/-! Deduce the plane regularity and scale estimates needed for propagation. -/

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


variable (h : Context a q r b r c z D)
include h


lemma Context.slice (cc : Function.Commute (D 0) (D 1))
    (mz : variableAt u z∈field l (triple a q r)) :
    SigmaThird.Slice q b r z c (across D b) (ahead D b) (field l (triple a q r)) := by
  refine ⟨h.later,h.step.mono (fun _ s => s.src.qp),oq.1,h.mr,mz,(h.oc mz).1,?_,h.first_b,
    ?_,?_,?_,h.second_b,commute cc h.nb,h.qa,h.za,?_,?_⟩
  · intro x i
    rw [across,first_at]
    exact mul_mem (inv_mem (closed h.dual _ h.mb)) (closed h.dual _ i)
  · simp [ahead,second_at,first_at,h.dq]
  · simp [across,first_at,h.dt]
  · simp [ahead,second_at,first_at,h.dt]
  · intro x i y j d e
    rw [h.align]
    exact h.admits ⟨i,d⟩ ⟨j,e⟩ ot
  intro x i k α p s
  rw [h.align]
  exact (h.scale ⟨i,k⟩ oq ot s h.qa.2 h.ra.2 (by linarith)).up (by linarith)

theorem Context.live (cc : Function.Commute (D 0) (D 1))
    (mz : variableAt u z∈field l (triple a q r)) : ahead D b (variableAt u z)≠0 :=
  (h.slice cc mz).propagate h.sc

#print axioms Context.slice
#print axioms Context.live
end
end SigmaJac3
