import SigmaTripleStepActual
import SigmaTripleStepNested

/-! Propagate independence to the next triple on every broad three-transition sample. -/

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


theorem forward3 (s : ∀ᶠ i in u,Chain (N i) 3 (A i) (R i))
    (d : Broad u N (start R A 0)) (h : Limited u N A R 0) (g : Independent l A R 0) :
    Independent l A R 1 ∧ chart l A R 1 ≤ chart l A R 0 ∧
      Order u N 1 (variableAt u (atIndex R 0)) ∧
      Order u N 1 (variableAt u (atIndex R 1)) ∧
      Order u N 1 (variableAt u (atIndex R 2)) := by
  have p : ∀ᶠ i in u,Chain (N i) 2 (A i) (R i) :=
    s.mono fun _ t => ⟨fun j _ => t.1 j (by omega),fun j _ => t.2 j (by omega)⟩
  obtain ⟨D,v,c⟩ := context p d h g
  have y := last s d h g
  exact ⟨v.propagate c y,within _ _ _ _ _ l v.mb y,v.qa,v.ra,v.za⟩

lemma next (s : ∀ᶠ i in u,Chain (N i) m (A i) (R i))
    (d : Broad u N (start R A 0)) (e : j+3≤ m)
    (h : Limited u N A R j) (g : Independent l A R j) :
    Independent l A R (j+1) ∧ chart l A R (j+1) ≤ chart l A R j := by
  have z := forward3 (sub s e) (forward s d j (by omega)) h g
  exact ⟨z.1,z.2.1⟩

#print axioms forward3
#print axioms next
end
end SigmaTripleStep
