import SigmaPlaceStable

/-! The first square base remains transcendental over the table constants modulo the second. -/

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
open Polynomial

variable (f : Window a q r b P Q)
include f

theorem Window.avoid (p : Polynomial (constants l)) (n : p≠0) :
    aeval (variableAt u q) p/variableAt u r ∉ place u r := by
  intro s
  by_cases h : p.natDegree=0
  · rw [eq_C_of_natDegree_eq_zero h] at n s
    rw [aeval_C] at s
    have j : p.coeff 0≠0 := fun z => n (by rw [z,map_zero])
    have g : (p.coeff 0 : U u)≠0 := Subtype.coe_ne_coe.mpr j
    apply no_inverse f.prime
    change (p.coeff 0 : U u)/variableAt u r∈place u r at s
    simpa only [div_eq_mul_inv,inv_mul_cancel_left₀ g] using
      mul_mem (f.constant_inv (p.coeff 0).property) s
  exact Window.avoid (derivative p) (derivative_ne_zero.mpr h) (f.derive p s)
termination_by p.natDegree
decreasing_by exact natDegree_derivative_lt h

lemma Window.inverse_eval (p : Polynomial (constants l)) :
    (aeval (variableAt u q) p)⁻¹∈place u r := by
  by_cases n : p=0
  · rw [n,map_zero,inv_zero];exact zero_mem _
  by_contra t
  exact f.avoid p n (fall_mem f.prime t (f.ring (table_eval l q p)))

lemma Window.line (h : x∈adjoin (constants l) {variableAt u q}) : x∈place u r := by
  obtain ⟨p,w,rfl⟩ := (mem_adjoin_simple_iff _ _).mp h
  rw [div_eq_mul_inv]
  exact mul_mem (f.ring (table_eval l q p)) (f.inverse_eval w)

#print axioms Window.avoid
#print axioms Window.inverse_eval
#print axioms Window.line
end
end SigmaPlace
