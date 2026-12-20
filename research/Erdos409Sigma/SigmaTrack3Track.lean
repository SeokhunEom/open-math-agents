import SigmaTrack3Vanish

/-! Consider two-sided broad chains at height at most four up to a subpower. -/

namespace SigmaTrack3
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
open SigmaTables (Broad constants plain atIndex)
open SigmaSharp (Rule Fits Predicts Row matchesRow narrow)
open SigmaCofactor (start RareList rare_empty)
open SigmaSieve (Chain)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
open SigmaTables (exps expansion witness)
open SigmaCoding3 (Quad)
open SigmaWidePath (Tables suffix indexed select)
open SigmaConvert3 (Idx State transform)
open MvPolynomial
variable {a q r b z : ℕ → ℕ} {A T : ℕ → ℕ → ℕ} {I J : Type} {d e k m n j : ℕ}
open SigmaTripleStep (space chart Free Independent Cap Limited)
open SigmaJac3 (triple)
open SigmaTables (coords)
open SigmaThreeMin (Step)
variable {v w : ℤ}

structure Track (u : Ultrafilter ℕ) (N : ℕ → ℕ) where
  A : ℤ → ℕ → ℕ
  Q : ℤ → ℕ → ℕ
  broad : ∀ j,Broad u N (fun i => A j i*Q j i^2)
  chain : ∀ j,∀ᶠ i in u,Chain (N i) 4 (suffix A j i) (suffix Q j i)
  cap : ∀ j,Cap u N (A j) (Q j)

variable (t : Track u N) (v : ℤ)

lemma Track.run (k : ℕ) :
    ∀ᶠ i in u,Chain (N i) k (suffix t.A v i) (suffix t.Q v i) := by
  have h : ∀ᶠ i in u,∀ j∈range (k+1),Chain (N i) 4
      (suffix t.A (v+j) i) (suffix t.Q (v+j) i) := by
    rw [eventually_all_finset]
    exact fun j _ => t.chain _
  filter_upwards [h] with i g
  constructor
  · intro j s
    simpa only [suffix,Nat.cast_zero,add_zero] using
      (g j (mem_range.mpr (by omega))).1 0 (by decide)
  intro j s
  simpa only [suffix,Nat.cast_zero,add_zero,Nat.cast_add,Nat.cast_one,add_assoc,zero_add] using
    (g j (mem_range.mpr (by omega))).2 0 (by decide)

lemma Track.pairs : Broad u N (start (suffix t.Q v) (suffix t.A v) 0) := by
  apply (t.broad v).map SigmaStateRules.asState
  exact Eventually.of_forall fun i => by simp [suffix,SigmaStateRules.asState]

lemma Track.step :
    ∀ᶠ i in u,Step (N i) (t.Q v i) (t.A v i) (t.Q (v+1) i) (t.A (v+1) i) := by
  simpa only [atIndex,suffix,Nat.cast_zero,add_zero,zero_add,Nat.cast_one] using!
    SigmaTripleStep.transition (t.chain v) (by decide : 0<4)

lemma Track.limited : Limited u N (suffix t.A v) (suffix t.Q v) 0 := by
  simpa only [Limited,indexed,Nat.cast_zero,add_zero] using! t.cap v

def Track.free (l : Tendsto N u atTop) :=
  Free l (t.A v) (t.Q v) (t.Q (v+1))

lemma Track.start (l : Tendsto N u atTop) (i : t.free v l) :
    Independent l (suffix t.A v) (suffix t.Q v) 0 := by
  simpa only [Independent,indexed,Nat.cast_zero,add_zero,Nat.cast_one] using! i

#print axioms Track.run
#print axioms Track.pairs
#print axioms Track.step
#print axioms Track.limited
#print axioms Track.start
end
end SigmaTrack3
