import SigmaAffineLink

/-! Specialization preserves inversion when its image is nonzero. -/

namespace SigmaAffine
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
variable {P₁ Q₁ : Partial l} {v g h : U u}
open SigmaBranch (flow flow_a flow_q zeroAt clear_third contains)
open SigmaRecover
variable {α β γ : U u}

lemma Link.unit (h : Link l r z x y) (e : Window b r z c P₁ Q₁) (k : y≠0) :
    invertible u z x := by
  have a : invertible u z y := ⟨k,h.right,e.line (inv_mem h.line)⟩
  obtain ⟨j,t,w⟩ := h.diff
  rw [sub_eq_iff_eq_add.mp w]
  exact a.perturb e.prime t

lemma Link.inv (h : Link l r z x y) (e : Window b r z c P₁ Q₁) (k : y≠0) :
    Link l r z x⁻¹ y⁻¹ := by
  have a := h.unit e k
  refine ⟨a.2.2,inv_mem h.line,?_⟩
  convert h.diff.mul (neg_mem (mul_mem a.2.2 (e.line (inv_mem h.line)))) using 1
  have v := a.1
  field_simp
  ring

lemma Link.div (h : Link l r z x y) (j : Link l r z v w)
    (e : Window b r z c P₁ Q₁) (k : w≠0) : Link l r z (x/v) (y/w) := by
  rw [div_eq_mul_inv,div_eq_mul_inv]
  exact h.mul (j.inv e k)

lemma Link.raise (m : Link l r z x y) (s : w∈place u z) (d : zeroAt u z (w-x)) :
    Link l r z w y := by
  refine ⟨s,m.line,?_⟩
  convert d.add m.diff using 1
  ring

#print axioms Link.unit
#print axioms Link.inv
#print axioms Link.div
#print axioms Link.raise
end
end SigmaAffine
