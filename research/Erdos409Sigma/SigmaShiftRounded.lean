import SigmaShiftRequirements

/-! Rounding a row modulo the p-adic integers preserves its coarsened bound. -/

namespace SigmaShift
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
open SigmaProbes (sample lift lift_sample form_lift)
open SigmaCoarse
variable {q b₀ d : ℕ} {X Y : I → A p l} {e f g : I → U u} {r t : ℕ → ℕ}
variable {P : Plan x Y d} {G : ℕ → I → ℚ} {s : ℕ → ℕ}

def roundedRow (p : ℕ) (G : ℕ → I → ℚ) (n : ℕ) (i : I) := roundAt p (G n i)

lemma change (h : cost x Y j (lift u G) ∈ A p l) :
    cost x Y j (lift u (roundedRow p G)) ∈ A p l := by
  let f v := lift u G v-lift u (roundedRow p G) v
  have e (v) : f v ∈ A p l := by
    unfold f SigmaProbes.lift
    rw [←map_sub,mkA]
    exact cheap l (.of_forall fun i => rounded p (G i v))
  have t : form f (row Y) ∈ A p l := by
    apply sum_mem
    exact fun i _ => mul_mem (e i) (Y i).property
  have w : cost x Y j (lift u (roundedRow p G))=cost x Y j (lift u G)-form f (row Y) := by
    rw [show f=lift u G-lift u (roundedRow p G) from rfl,SigmaProbes.form_sub,cost,cost]
    abel
  rw [w]
  exact sub_mem h t

#print axioms change
end
end SigmaShift
