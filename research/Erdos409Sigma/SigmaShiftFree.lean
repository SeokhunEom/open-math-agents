import SigmaShiftImprove
import SigmaShiftDivide

/-! Optimality excludes dependence in the residue field. -/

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
open SigmaMinor (Bounded)
open SigmaProbes (combine combine_mem compose)
variable {D : Option I → U u}

theorem Plan.free (P : Plan x Y d) :
    ∃ j f,(∃ h : Good x Y j f,
      res p l ⟨_,h.fit⟩ ∉ Submodule.span (K p l) (Set.range (line Y))) := by
  obtain ⟨j,f,h,b⟩ := P.attained
  refine ⟨j,f,h,?_⟩
  intro q
  obtain ⟨C,m,r⟩ := subtract q
  obtain ⟨k,t,a,e⟩ := higher r
  change (cost x Y j f - (∑ i,C i*Y i).val)/sh u p k∈A p l at e
  rw [lift_form] at e
  have w := b _ _ (divide h m t e)
  exact a (by rwa [show j+k-j=k by ext;simp only [Pi.sub_apply,Pi.add_apply];omega] at w)

#print axioms Plan.free
end
end SigmaShift
