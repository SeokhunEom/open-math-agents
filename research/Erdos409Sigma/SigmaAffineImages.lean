import SigmaAffineInverse

/-! The residue values on the middle line which lift to a prescribed intermediate field. -/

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

def images (e : Window b r z c P₁ Q₁) (F : IntermediateField (constants l) (U u)) :
    IntermediateField (constants l) (U u) where
  carrier := {y | ∃ x∈F,Link l r z x y}
  algebraMap_mem' := by
    intro t
    exact ⟨_,F.algebraMap_mem t,Link.same e ((axis l r).algebraMap_mem t)⟩
  add_mem' := by
    rintro _ _ ⟨x,a,p⟩ ⟨y,b,q⟩
    exact ⟨_,add_mem a b,p.add q⟩
  mul_mem' := by
    rintro _ _ ⟨x,a,p⟩ ⟨y,b,q⟩
    exact ⟨_,mul_mem a b,p.mul q⟩
  inv_mem' := by
    rintro y ⟨x,a,p⟩
    by_cases n : y=0
    · rw [n,inv_zero]
      exact ⟨0,zero_mem F,Link.same e (zero_mem _)⟩
    exact ⟨_,inv_mem a,p.inv e n⟩

abbrev lifted (e : Window b r z c P₁ Q₁) :=
  images e (stateField l b r).acl

lemma constant (e : Window b r z c P₁ Q₁) (a : x∈constants l) :
    Link l r z x x :=
  Link.same e ((axis l r).algebraMap_mem ⟨_,a⟩)

lemma linkR (e : Window b r z c P₁ Q₁) :
    Link l r z (variableAt u r) (variableAt u r) :=
  Link.same e (subset_adjoin _ _ (Set.mem_singleton _))

lemma Link.phi (h : Link l r z x y) : Link l r z (phi x) (phi y) := by
  exact ((h.pow 2).add h).add ⟨one_mem _,one_mem _,0,zero_mem _,by rw [sub_self,mul_zero]⟩

#print axioms constant
#print axioms linkR
#print axioms Link.phi
end
end SigmaAffine
