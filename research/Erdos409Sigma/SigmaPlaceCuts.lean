import SigmaPlaceEntry

/-! No moving nonzero linear section in the next base occurs on a broad set. -/

namespace SigmaPlace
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
open SigmaSharp
open SigmaTables (Broad plain constants axes Partial Surface input atIndex listed allowed ringAt jac)
open SigmaThreeMin (Step)
open SigmaGenericPair (pair)
variable {u : Ultrafilter ℕ} {N a q b r z c m : ℕ → ℕ} {l : Tendsto N u atTop}
variable {x y w t : U u} {P Q D : Partial l} {i k n d : ℕ}
open SigmaCofactor (start forward)
open SigmaSieve (Chain)
variable {A R : ℕ → ℕ → ℕ}
open SigmaTables (exps coords)
open MvPolynomial
variable {I : Type} [Fintype I]

def cut (d : ℕ) (c : Index d → ℚ) (a q r : ℕ) :=
  c≠0 ∧ ∑ t,c t*entry a q r d t=0

theorem avoid_cut (l : Tendsto N u atTop) (s : ∀ᶠ i in u,region (N i) (A i) (R i))
    (v : Broad u N (start R A 0)) {c : ℕ → Index d → ℚ} (b : Small u N plain c) :
    ¬∀ᶠ i in u,cut d (c i) (A i 0) (R i 0) (R i 1) := by
  intro h
  have g := full_row l s v d
  have e : row (pair u (atIndex A 0) (atIndex R 0)) (variableAt u (atIndex R 1)) d =
      fun t => liftQ u (fun i => entry (A i 0) (R i 0) (R i 1) d t) :=
    funext fun j => (lift_entry u (atIndex A 0) (atIndex R 0) (atIndex R 1) j).symm
  rw [e] at g
  have t := nonvanishing g b (h.mono fun _ a => a.1)
  obtain ⟨i,p,q⟩ := (t.and h).exists
  exact p q.2

#print axioms avoid_cut
end
end SigmaPlace
