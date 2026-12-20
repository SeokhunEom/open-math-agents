import SigmaJac3Context

/-! Field membership and derivatives of the three independent coordinates. -/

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


lemma mem (l : Tendsto N u atTop) (a q t : ℕ → ℕ) (j) :
    coords u (triple a q t) j ∈ field l (triple a q t) :=
  le_acl _ (subset_adjoin _ _ ⟨j,rfl⟩)

lemma initial (l : Tendsto N u atTop) (a q t : ℕ → ℕ) :
    variableAt u a ∈ field l (triple a q t) ∧ variableAt u q ∈ field l (triple a q t) ∧
    variableAt u t ∈ field l (triple a q t) :=
  ⟨mem l a q t 0,mem l a q t 1,mem l a q t 2⟩

variable (h : Context a q t b r c z D)
include h


lemma Context.da (i) : D i (variableAt u a)=if i=0 then 1 else 0 := h.dual i 0
lemma Context.dq (i) : D i (variableAt u q)=if i=1 then 1 else 0 := h.dual i 1
lemma Context.dt (i) : D i (variableAt u t)=if i=2 then 1 else 0 := h.dual i 2

lemma Context.first (x : U u) :
    cube D ![x,variableAt u q,variableAt u t]=D 0 x := by
  simp [cube,Matrix.det_fin_three,h.dq,h.dt]

lemma Context.nr : variableAt u r≠0 := prime_nz (h.step.mono fun _ s => s.dst.qp)
lemma Context.nz : variableAt u z≠0 := prime_nz (h.later.mono fun _ s => s.dst.qp)
lemma Context.nv : vol u r z≠0 := mul_ne_zero (pow_ne_zero 2 h.nr) h.nz

#print axioms mem
#print axioms initial
#print axioms Context.da
#print axioms Context.dq
#print axioms Context.dt
#print axioms Context.first
#print axioms Context.nr
#print axioms Context.nz
#print axioms Context.nv
end
end SigmaJac3
