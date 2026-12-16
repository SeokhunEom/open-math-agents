import SigmaCofactorMarks

/-! Breadth survives forward shifts because each exact successor has only subpower many predecessors. -/

namespace SigmaCofactor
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
open SigmaGenericPair (pair atPoint column evaluate)
open SigmaLookup (Short Small)
open SigmaLong (eqn eqn_bi)
open SigmaAtlas (Bidegree)
open SigmaRigidPaths (OnAny)
open Polynomial
variable {u : Ultrafilter ℕ} {N q a : ℕ → ℕ} {l : Tendsto N u atTop}
variable {I J : Type} {c : ℕ → J} {h k m n : ℕ}
open SigmaTables (Broad atIndex input)
open SigmaSieve (Chain)
open SigmaOrbit (boundedHeight)
variable {A Q : ℕ → ℕ → ℕ} {j : ℕ}

theorem forward (s : ∀ᶠ i in u,Chain (N i) m (A i) (Q i))
    (a : Broad u N (start Q A 0)) : ∀ j ≤ m,Broad u N (start Q A j) := by
  intro j
  induction j with
  | zero => exact fun _ => a
  | succ j ih =>
    intro p d V h
    let W := fun n (z : ℕ × ℕ) => SigmaPowerStarts.back n (z.2*z.1^2)
    have y : ∀ᶠ n in atTop,((V n).biUnion (W n)).card^(2*d+1+1) ≤ n^(2*d+1) := by
      filter_upwards [h,SigmaPowerStarts.back_card (2*(d+1)) (by omega)] with n hn k
      exact SigmaPairTarget.union_bound (W n) hn (fun _ => k _)
    filter_upwards [s,ih (by omega) _ _ y] with i hi e
    intro t
    exact e (mem_biUnion.mpr ⟨_,t,SigmaPowerStarts.back_mem
      (hi.1 _ p).2.2.2.2.2.2.2 (hi.2 j p)⟩)

abbrev shift (A : ℕ → ℕ → ℕ) (j i k : ℕ) := A i (j+k)

theorem marks (s : ∀ᶠ i in u,Chain (N i) 5 (A i) (Q i))
    (a : Broad u N (start Q A 0))
    (b : ∀ j≤3,boundedHeight l (rate N) (variableAt u (atIndex A j))) (k : ℕ) :
    ∀ j≤2,Marked u N (atIndex Q j) (atIndex A j) k := by
  intro j e
  have z : ∀ᶠ i in u,Chain (N i) 2 (shift A j i) (shift Q j i) := by
    filter_upwards [s] with i hi
    exact ⟨fun x _ => hi.1 (j+x) (by omega),fun x _ => hi.2 (j+x) (by omega)⟩
  exact mark z (forward s a j (by omega)) (b j (by omega)) (b (j+1) (by omega)) k

#print axioms forward
#print axioms marks
end
end SigmaCofactor
