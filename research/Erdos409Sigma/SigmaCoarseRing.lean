import SigmaCoarseBudget

/-! The valuation ring at a fixed prime after coarsening by subpower factors. -/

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

omit [Fact p.Prime] in
lemma cheap_mk (a : ℕ → ℚ) : Cheap p u N (liftQ u a).rep ↔ Cheap p u N a := by
  unfold Cheap
  apply exists_congr
  intro b
  apply and_congr_right
  intro _
  apply eventually_congr
  filter_upwards [eventually_rep_mk u a] with i h
  rw [show (liftQ u a).rep i = a i from h]

omit [Fact p.Prime] in
lemma cheap (l : Tendsto N u atTop) (h : ∀ᶠ i in u,padicNorm p (a i) ≤ 1) :
    Cheap p u N a :=
  ⟨0,Light.zero p l,by simpa using h⟩

def localRing (p : ℕ) [Fact p.Prime] (l : Tendsto N u atTop) : Subring (U u) where
  carrier := {x | Cheap p u N x.rep}
  zero_mem' := by
    change Cheap p u N (0:U u).rep
    rw [←map_zero (liftQ u),cheap_mk]
    exact cheap l (by simp)
  one_mem' := by
    change Cheap p u N (1:U u).rep
    rw [←map_one (liftQ u),cheap_mk]
    exact cheap l (by simp)
  neg_mem' := by
    intro x h
    change Cheap p u N (-x).rep
    rw [←mk_rep x,←map_neg,cheap_mk]
    simpa [Cheap] using (show Cheap p u N x.rep from h)
  mul_mem' := by
    intro x y h g
    change Cheap p u N (x*y).rep
    rw [←mk_rep x,←mk_rep y,←map_mul,cheap_mk]
    exact Cheap.mul h g
  add_mem' := by
    intro x y h g
    change Cheap p u N (x+y).rep
    rw [←mk_rep x,←mk_rep y,←map_add,cheap_mk]
    exact Cheap.add h g

#print axioms cheap_mk
#print axioms cheap
#print axioms localRing
end
end SigmaCoarse
