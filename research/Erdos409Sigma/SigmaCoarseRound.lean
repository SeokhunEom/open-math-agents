import SigmaCoarseClosed

/-! A canonical residue for a rational number modulo the p-adic integers. -/

namespace SigmaCoarse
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
open SigmaWidePath (Tables)
open SigmaRange (Dash)
open SigmaProbes (form)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop} {p : ℕ} [Fact p.Prime]
variable {x y z : U u} {a b c : ℕ → ℚ} {j k : ℕ → ℕ}
variable {I : Type} [Fintype I] {Z : I → U u}

def roundAt (p : ℕ) (x : ℚ) := Classical.epsilon (fun y : ℚ => padicNorm p (x-y)≤1)

omit [Fact p.Prime] in
lemma rounded (p : ℕ) (x : ℚ) : padicNorm p (x-roundAt p x)≤1 :=
  Classical.epsilon_spec (p:=fun y : ℚ => padicNorm p (x-y)≤1) ⟨x,by simp⟩

lemma same {x y : ℚ} (h : padicNorm p (x-y)≤1) : roundAt p x=roundAt p y := by
  unfold roundAt
  congr 1
  funext t
  apply propext
  refine ⟨fun a => ?_,fun b => ?_⟩
  · simpa only [sub_sub_sub_cancel_left] using SigmaPeak.subBound a h
  · simpa using SigmaPeak.bound h b

#print axioms rounded
#print axioms same
end
end SigmaCoarse
