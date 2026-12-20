import SigmaTripleStepMargin

/-! Move the chain and read off a transition at any fixed position. -/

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


lemma sub {d : ℕ} (s : ∀ᶠ i in u,Chain (N i) m (A i) (R i)) (e : j+d≤ m) :
    ∀ᶠ i in u,Chain (N i) d (shift A j i) (shift R j i) :=
  s.mono fun _ p => ⟨fun v _ => p.1 (j+v) (by omega),fun v _ => p.2 (j+v) (by omega)⟩

lemma transition (s : ∀ᶠ i in u,Chain (N i) m (A i) (R i)) (e : j< m) :
    ∀ᶠ i in u,Step (N i) (atIndex R j i) (atIndex A j i)
      (atIndex R (j+1) i) (atIndex A (j+1) i) := by
  filter_upwards [s] with i h
  obtain ⟨pa,pq,_,_,_,la,lq,c⟩ := h.1 j e.le
  obtain ⟨pb,pr,_,_,_,lb,lr,d⟩ := h.1 (j+1) e
  exact ⟨⟨pq,pa,lq,la,c⟩,⟨pr,pb,lr,lb,d⟩,h.2 j e⟩

lemma mod3 (s : ∀ᶠ i in u,Chain (N i) m (A i) (R i)) (e : j≤ m) :
    ∀ᶠ i in u,atIndex R j i%3=2 := by
  filter_upwards [s] with i h
  obtain ⟨_,_,_,t,p,_,_,_⟩ := h.1 j e
  exact p

#print axioms sub
#print axioms transition
#print axioms mod3
end
end SigmaTripleStep
