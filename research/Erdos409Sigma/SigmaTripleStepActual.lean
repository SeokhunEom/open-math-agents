import SigmaTripleStepShift
import SigmaTripleStepAlgebraic

/-! Build the chart on the actual first two transitions using unlabelled independence. -/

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


lemma full (h : Free l a q t)
    (m : ∀ᶠ i in u,Step (N i) (q i) (a i) (r i) (b i))
    (n : ∀ᶠ i in u,Step (N i) (r i) (b i) (z i) (c i)) (e : t=r ∨ t=z) :
    AlgebraicIndependent (lookup l plain) (coords u (triple a q t)) := by
  apply SigmaTables.arbitrary h
  have u₀ := SigmaDouble.nat_small l (m.mono fun _ i => i.src.other)
  have u₁ := SigmaDouble.nat_small l (m.mono fun _ i => i.src.base)
  have u₂ : variableAt u t∈small (rate_top l) := by
    rcases e with i|i
    · rw [i];exact SigmaDouble.nat_small l (m.mono fun _ i => i.dst.base)
    rw [i];exact SigmaDouble.nat_small l (n.mono fun _ i => i.dst.base)
  intro j
  fin_cases j
  · exact u₀
  · exact u₁
  exact u₂

lemma context (s : ∀ᶠ i in u,Chain (N i) 2 (A i) (R i))
    (d : Broad u N (start R A 0)) (h : Limited u N A R 0)
    (g : Independent l A R 0) :
    ∃ D : Fin 3 → Partial l,Context (atIndex A 0) (atIndex R 0) (atIndex R 1)
      (atIndex A 1) (atIndex R 1) (atIndex A 2) (atIndex R 2) D ∧
      Function.Commute (D 0) (D 1) := by
  have x := transition s (by decide : 0<2)
  have y := transition s (by decide : 1<2)
  obtain ⟨D,ax,co⟩ := SigmaJac3.dual_exists g
  refine ⟨D,⟨x,y,mod3 s (by decide),Or.inl rfl,
    broad (SigmaSharp.pair_broad d) _,full g x y (Or.inl rfl),ax,?_,
    (SigmaJac3.initial _ _ _ _).2.2,h⟩,co⟩
  exact (ax 0 2).trans (ite_eq_right (by decide))

#print axioms full
#print axioms context
end
end SigmaTripleStep
