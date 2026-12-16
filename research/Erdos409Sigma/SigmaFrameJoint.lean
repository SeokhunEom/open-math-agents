import SigmaFrameFree

/-! Joint integrality over the smaller constants in the presence of a new scale. -/

namespace SigmaFrame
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
variable {B : Type} [Field B] [Algebra B (U u)]
variable {F : Subfield (U u)}

lemma joint (e : Window b r z c P₁ Q₁) (h : F≤constants l)
    (s : x∈constants l) (n : x≠0) (k : Transcendental F x) :
    ∀ t∈source F (variableAt u b*variableAt u r^2) (x*variableAt u r),t∈place u z := by
  let V := x*variableAt u r
  let Y := variableAt u b*variableAt u r^2
  let G := adjoin F {V}
  let T := adjoin G {Y}
  have d : ∀ t : G,algebraMap G (U u) t∈axis l r := by
    intro t
    change t.val∈axis l r
    have g := t.property
    generalize t.val = w at g ⊢
    induction g using IntermediateField.adjoin_induction with
    | mem y p =>
      obtain rfl := Set.mem_singleton_iff.mp p
      exact mul_mem (SigmaAffine.constant e s).line (SigmaAffine.linkR e).line
    | algebraMap c => exact (axis l r).algebraMap_mem ⟨_,h c.property⟩
    | add _ _ _ _ a b => exact add_mem a b
    | inv _ _ v => exact inv_mem v
    | mul _ _ _ _ a b => exact mul_mem a b
  have m := SigmaAffine.linkH e
  have j : ∀ t∈T,t∈place u z := lift e d m.mem m.line m.diff (free_graph e h s n k)
  intro t p
  apply j
  induction p using IntermediateField.adjoin_induction with
  | mem y v =>
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at v
    rcases v with rfl|rfl
    · exact subset_adjoin _ _ (Set.mem_singleton _)
    exact T.algebraMap_mem ⟨_,subset_adjoin _ _ (Set.mem_singleton _)⟩
  | algebraMap c => exact T.algebraMap_mem ⟨_,G.algebraMap_mem c⟩
  | add _ _ _ _ a b => exact add_mem a b
  | inv _ _ v => exact inv_mem v
  | mul _ _ _ _ a b => exact mul_mem a b

#print axioms joint
end
end SigmaFrame
