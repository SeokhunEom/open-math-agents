import SigmaPlaceTangent

/-! The tangent direction sends the first base to a unit. -/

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
variable (f : Window a q r b P Q)
include f

lemma Window.unit : tangent r P Q (variableAt u q) ≠ 0 ∧
    (tangent r P Q (variableAt u q))⁻¹ ∈ place u r := by
  have g := f.test
  refine ⟨by intro e;rw [e,zero_div] at g;exact g (zero_mem _),?_⟩
  by_contra h
  apply g (fall_mem f.prime h ?_)
  rw [tangent_apply]
  exact f.clear f.next (source_mem l a q false) (nat_mem l r) (nat_mem l q)

lemma Window.fresh : ¬Small u N plain r := by
  intro k
  have h := SigmaTables.read_base f.step l k
  have e : P (variableAt u r)=0 := P.map_algebraMap ⟨_,h⟩
  have d : Q (variableAt u r)=0 := Q.map_algebraMap ⟨_,h⟩
  apply f.unit.1
  rw [tangent_apply,jac,e,d,zero_mul,zero_mul,sub_zero,mul_zero]

lemma Window.ring (h : x∈ringAt l) : x∈place u r := table_mem f.prime f.fresh h

lemma Window.constant (h : x∈constants l) : x∈place u r :=
  f.ring (SigmaTables.fixed h)

lemma Window.constant_inv (h : x∈constants l) : x⁻¹∈place u r :=
  f.constant (inv_mem h)

lemma Window.tangent_integral (s : x∈belongs l a q) (t : x∈regular l) :
    tangent r P Q x∈place u r := by
  rw [tangent,SigmaJacobianPlane.eval_coord]
  exact f.clear f.next s (nat_mem l r) t

#print axioms Window.unit
#print axioms Window.fresh
#print axioms Window.tangent_integral
end
end SigmaPlace
