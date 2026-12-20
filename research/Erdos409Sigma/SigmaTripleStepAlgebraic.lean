import SigmaTripleStepMargin
import SigmaTripleStepBreadth

/-! A third transition bounds the transcendence degree of the observed coordinates. -/

namespace SigmaTripleStep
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
open SigmaTables (atIndex record)
open SigmaSieve (Chain)
open SigmaCofactor (shift start forward)
open SigmaJac3 (triple Context bracket ok ahead)
variable {A R : ℕ → ℕ → ℕ} {m j : ℕ}


abbrev space (l : Tendsto N u atTop) (a q r : ℕ → ℕ) :=
  field l (triple a q r)

abbrev chart (l : Tendsto N u atTop) (A R : ℕ → ℕ → ℕ) (j : ℕ) :=
  space l (atIndex A j) (atIndex R j) (atIndex R (j+1))

abbrev Independent (l : Tendsto N u atTop) (A R : ℕ → ℕ → ℕ) (j : ℕ) :=
  Free l (atIndex A j) (atIndex R j) (atIndex R (j+1))

abbrev Limited (u : Ultrafilter ℕ) (N : ℕ → ℕ) (A R : ℕ → ℕ → ℕ) (j : ℕ) :=
  Cap u N (atIndex A j) (atIndex R j)

theorem last (s : ∀ᶠ i in u,Chain (N i) 3 (A i) (R i))
    (d : Broad u N (start R A 0))
    (h : Limited u N A R 0) (g : Independent l A R 0) :
    variableAt u (atIndex R 2)∈chart l A R 0 := by
  rw [chart,space,field,mem_acl]
  by_contra t
  have m := margin l s h
  apply SigmaTables.dependence (l:=l) (by decide : 0<3) (by decide : 0<2) m
    (record_broad s (SigmaSharp.pair_broad d))
  apply SigmaTables.arbitrary _ (SigmaTables.capped m l)
  exact SigmaJac3.scale_triple g t rfl rfl rfl (base R A u)

#print axioms last
end
end SigmaTripleStep
