import SigmaBridgeProjection

/-! The selected coordinates have uniformly bounded logarithmic height. -/

namespace SigmaBridge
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
open ArithmeticJacobian
open SigmaSaving (Axis join rat multipliers balance shared large_unit swap_root profit columns
  root_dual prime_dual front blocks slopes_det diag roots)
open SigmaTall (Chart point factor Cell)
open SigmaUltralog (Z N)
open SigmaSaving (Params params data shift_back lift_affine)
open SigmaUltralog (N_add N_mul N_ne)
variable {A I : Type} {u : Ultrafilter ℕ}
variable {x : ℕ → I → Path} {s : ℕ → A → ℕ}
variable {lvl Q B : ℕ → ℕ} {c : ℕ → Fin 2 → ℕ}
variable (e : ∀ n,Pack (lvl n) (Q n) (B n) (c n) (x n))

include e
lemma moderate (l : Tendsto lvl u atTop) (sp : ∀ n i,0< s n i ∧ s n i ≤ lvl n) :
    ∀ i,axisSet u s x i∈small (rate_top l) := by
  rintro ((i|i)|i|i)
  · exact SigmaSieve.moderate (U₀:=lvl) (m:=1) (rate_top l) (z:=fun n => s n i)
      (fun n => (sp n i).1) (fun n => by rw [pow_one];exact (sp n i).2)
  · exact SigmaSieve.moderate (U₀:=lvl) (m:=2) (rate_top l) (z:=fun n => (x n i).t)
      (fun n => ((e n).row i).root) (fun n => ((e n).row i).tle)
  · exact SigmaSieve.moderate (U₀:=lvl) (m:=2) (rate_top l) (z:=fun n => (x n i).x)
      (fun n => ((e n).row i).first) (fun n => ((e n).row i).xle)
  exact SigmaSieve.moderate (U₀:=lvl) (m:=width) (rate_top l) (z:=fun n => (x n i).q)
    (fun n => ((e n).row i).next.xp) (fun n => ((e n).row i).next.x_cap)

lemma family_boxes (u : Ultrafilter ℕ) (sp : ∀ n i,0< s n i ∧ s n i≤ lvl n) :
    Boxes u lvl Q (fixed s x) (col x Path.x) (col x (SigmaFourth.geom ∘ Path.t))
      (offsets Q B c x) (col x Path.q) (col x Path.a) (col x Path.y) (col x Path.b) :=
  .of_forall fun n => (e n).box (s:=s n) (fun i => (sp n i).1)

#print axioms moderate
#print axioms family_boxes
end
end SigmaBridge
