import SigmaTripleStepForward
import SigmaTripleStepFixed

/-! Four actual transitions determine the fourth base by implicit differentiation. -/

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


def Flow (l : Tendsto N u atTop) (q b r z w : ℕ → ℕ) :=
  ∃ P : Partial l,P (variableAt u b)=0 ∧ P (variableAt u r)=0 ∧
    P (variableAt u q)=1 ∧ ∃ s∈Base l,s≠0 ∧
    phi (variableAt u q)*P (variableAt u z)=s*variableAt u z*variableAt u w

theorem flow (s : ∀ᶠ i in u,Chain (N i) 4 (A i) (R i))
    (d : Broad u N (start R A 0))
    (h : Limited u N A R 0) (h' : Limited u N A R 1) (g : Independent l A R 0) :
    Flow l (atIndex R 0) (atIndex A 1) (atIndex R 1) (atIndex R 2) (atIndex R 3) := by
  have s₀ : ∀ᶠ i in u,Chain (N i) 3 (A i) (R i) :=
    s.mono fun _ t => ⟨fun j _ => t.1 j (by omega),fun j _ => t.2 j (by omega)⟩
  have p : ∀ᶠ i in u,Chain (N i) 2 (A i) (R i) :=
    s.mono fun _ t => ⟨fun j _ => t.1 j (by omega),fun j _ => t.2 j (by omega)⟩
  obtain ⟨D,v,c⟩ := context p d h g
  have z := last s₀ d h g
  obtain ⟨a,e,_⟩ := forward3 s₀ d h g
  have w := last (sub s (by decide : 1+3≤4)) (forward s d 1 (by decide)) h' a
  have t := v.slice c z
  exact ⟨_,t.qb,t.qr,t.dq,
    v.motion c z (transition s (by decide : 2<4)) (mod3 s (by decide)) (e w)⟩

#print axioms flow
end
end SigmaTripleStep
