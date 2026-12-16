import SigmaBothPlacesCofactor

/-! The derivation along the cofactor has a unit value at the preceding base. -/

namespace SigmaBothPlaces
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
open SigmaPlace
open Polynomial
open SigmaLogarithm (tangentAt)
open SigmaJacobianPlane (coord eval_coord)
open SigmaDouble
variable (f : Window a q r b P Q)

include f

lemma unit : invertible u b (tangentAt r b P Q (variableAt u q)) := by
  have s : variableAt u q∈belongs l a q := source_mem l a q false
  have t := clear f f.output s (nat_mem l b) (nat_mem l q)
  rw [jac,←eval_coord] at t
  have v := test f
  refine ⟨by intro e;rw [e,zero_div] at v;exact v (zero_mem _),t,?_⟩
  by_contra h
  exact v (fall_mem (prime f) h t)

lemma fresh : ¬Small u N plain b := by
  intro k
  have h : variableAt u b∈constants l := by
    refine SigmaTables.mem_constants.mpr ⟨?_,read_mk.mpr (k.map fun n => (n:ℚ))⟩
    apply mk_mem_bddHeight.mpr
    refine ⟨(3:ℕ),?_⟩
    filter_upwards [f.step] with i hi
    rw [log_nat hi.dst.ap.pos.ne',rate,←Real.log_pow,←Nat.cast_pow]
    exact log_le_nat hi.dst.ap.pos hi.dst.other
  have e : P (variableAt u b)=0 := P.map_algebraMap ⟨_,h⟩
  have d : Q (variableAt u b)=0 := Q.map_algebraMap ⟨_,h⟩
  apply (unit f).1
  rw [tangentAt,eval_coord,e,d,zero_mul,zero_mul,sub_zero,mul_zero]

lemma constant_inv (h : x∈constants l) : x⁻¹∈place u b :=
  table_mem (l:=l) (prime f) (fresh f) (SigmaTables.fixed (inv_mem h))

#print axioms unit
#print axioms fresh
#print axioms constant_inv
end
end SigmaBothPlaces
