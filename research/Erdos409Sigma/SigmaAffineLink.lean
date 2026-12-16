import SigmaLogarithmCongruences
import SigmaSeparationInvariant

/-! At the third prime, keep track of a value on the middle line. -/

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

structure Link (l : Tendsto N u atTop) (r z : ℕ → ℕ) (x y : U u) : Prop where
  mem : x∈place u z
  line : y∈axis l r
  diff : zeroAt u z (x-y)

lemma Link.right (h : Link l r z x y) : y∈place u z := by
  obtain ⟨j,k,t⟩ := h.diff
  have v := sub_mem h.mem (mul_mem (nat_place u z z) k)
  rwa [←t,sub_sub_cancel] at v

lemma Link.same (e : Window b r z c P₁ Q₁) (k : x∈axis l r) :
    Link l r z x x :=
  ⟨e.line k,k,0,zero_mem _,by rw [sub_self,mul_zero]⟩

lemma Link.add (h : Link l r z x y) (j : Link l r z v w) :
    Link l r z (x+v) (y+w) := by
  refine ⟨add_mem h.mem j.mem,add_mem h.line j.line,?_⟩
  convert h.diff.add j.diff using 1
  ring

lemma Link.neg (h : Link l r z x y) : Link l r z (-x) (-y) := by
  refine ⟨neg_mem h.mem,neg_mem h.line,?_⟩
  convert h.diff.mul (neg_mem (one_mem _)) using 1
  ring

lemma Link.mul (h : Link l r z x y) (j : Link l r z v w) :
    Link l r z (x*v) (y*w) := by
  refine ⟨mul_mem h.mem j.mem,mul_mem h.line j.line,?_⟩
  convert (j.diff.mul h.mem).add (h.diff.mul j.right) using 1
  ring

lemma Link.pow (h : Link l r z x y) (i : ℕ) :
    Link l r z (x^i) (y^i) := by
  induction i with
  | zero =>
    rw [pow_zero,pow_zero]
    exact ⟨one_mem _,one_mem _,0,zero_mem _,by rw [sub_self,mul_zero]⟩
  | succ i ih => rw [pow_succ,pow_succ];exact ih.mul h

#print axioms Link.right
#print axioms Link.same
#print axioms Link.add
#print axioms Link.neg
#print axioms Link.mul
#print axioms Link.pow
end
end SigmaAffine
