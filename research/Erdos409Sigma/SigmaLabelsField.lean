import SigmaLabelsDetermined

/-! The subfield determined by the level and label. -/

namespace SigmaLabels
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
open SigmaGenericPair (variableAt)
open SigmaFrame SigmaSharp Polynomial
variable {u : Ultrafilter ℕ} {N a q r z : ℕ → ℕ} {l : Tendsto N u atTop}
variable {x y : U u} {I J R S : Type} {d k m : ℕ}
variable {c : ℕ → J} {f : ℕ → R} {g : ℕ → S}

lemma of_mk {v : ℕ → ℚ} : Known u N c (liftQ u v).rep ↔ Known u N c v :=
  ⟨fun h => h.congr (eventually_rep_mk u v),
    fun h => h.congr (Filter.EventuallyEq.symm (eventually_rep_mk u v))⟩

def exactField (u : Ultrafilter ℕ) (N : ℕ → ℕ) (c : ℕ → J) : Subfield (U u) where
  carrier := {x | Known u N c x.rep}
  zero_mem' := by
    change Known u N c (0:U u).rep
    rw [←map_zero (liftQ u)]
    exact of_mk.mpr ⟨fun _ _ => 0,.of_forall fun _ => rfl⟩
  one_mem' := by
    change Known u N c (1:U u).rep
    rw [←map_one (liftQ u)]
    exact of_mk.mpr ⟨fun _ _ => 1,.of_forall fun _ => rfl⟩
  mul_mem' := by
    intro x y hx hy
    change Known u N c (x*y).rep
    rw [←mk_rep x,←mk_rep y,←map_mul]
    exact of_mk.mpr ((Known.pair hx hy).map fun t => t.1*t.2)
  add_mem' := by
    intro x y hx hy
    change Known u N c (x+y).rep
    rw [←mk_rep x,←mk_rep y,←map_add]
    exact of_mk.mpr ((Known.pair hx hy).map fun t => t.1+t.2)
  inv_mem' := by
    intro x hx
    change Known u N c (x⁻¹).rep
    rw [←mk_rep x,←mk_inv]
    exact of_mk.mpr (Known.map hx Inv.inv)
  neg_mem' := by
    intro x hx
    change Known u N c (-x).rep
    rw [←mk_rep x,←map_neg]
    exact of_mk.mpr (Known.map hx Neg.neg)

def scalars (l : Tendsto N u atTop) (c : ℕ → J) :=
  small (rate_top l) ⊓ exactField u N c

lemma le_tables (h : Small u N plain c) : scalars l c ≤ constants l := by
  intro t k
  exact ⟨k.1,(mem_lookup (l:=l)).mpr (small_label h k.2)⟩

#print axioms of_mk
#print axioms le_tables
end
end SigmaLabels
