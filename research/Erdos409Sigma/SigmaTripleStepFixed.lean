import SigmaTripleStepActual

/-! The next base over a table-valued middle base has no third independent direction. -/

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


theorem fixed (s : ∀ᶠ i in u,Chain (N i) 2 (A i) (R i))
    (d : Broad u N (start R A 0)) (h : Limited u N A R 0)
    (m : variableAt u (atIndex R 1)∈constants l) :
    ¬ Free l (atIndex A 0) (atIndex R 0) (atIndex R 2) := by
  intro g
  have x := transition s (by decide : 0<2)
  have y := transition s (by decide : 1<2)
  obtain ⟨D,ax,_⟩ := SigmaJac3.dual_exists g
  have v : Context (atIndex A 0) (atIndex R 0) (atIndex R 2)
      (atIndex A 1) (atIndex R 1) (atIndex A 2) (atIndex R 2) D :=
    ⟨x,y,mod3 s (by decide),Or.inr rfl,broad (SigmaSharp.pair_broad d) _,
      full g x y (Or.inr rfl),ax,(D 0).map_algebraMap ⟨_,m⟩,
      (space l _ _ _).algebraMap_mem (⟨_,m⟩ : constants l),h⟩
  exact v.no_jump rfl

#print axioms fixed
end
end SigmaTripleStep
