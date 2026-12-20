import SigmaBorderCompeting
import SigmaBorderOriginal

/-! A single finite presentation containing all five non-input parameters. -/

namespace SigmaBorder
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
open SigmaSharp (Rule Fits Predicts Row matchesRow narrow)
open SigmaCofactor (start RareList rare_empty)
open SigmaSieve (Chain)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
open SigmaTables (listed ringAt allowed)
variable {a q b r z c p N₁ : ℕ → ℕ} {x y t w : U u} {m d : ℕ}
open SigmaPlace (place mem_place prime_nz clear_mk)
open SigmaSharp (belongs)
open SigmaTables (Partial)
open Polynomial
variable {P Q : Partial l} {s : U u} {F : IntermediateField (constants l) (U u)}
open SigmaPlace (tangent fall_table no_inverse fall_mem)
open SigmaTables (bounded)
open SigmaTables (jac)
open SigmaSharp (source_mem zero_partials coordinates den_le_height log_abs num_nonneg price)
open SigmaGenericPair (pair)
open SigmaLocalization (fractions)
open ArithmeticJacobian SigmaSum
open SigmaExcess (split_height den_eq)
variable {δ η : ℝ} {P₁ Q₁ : Partial l}
open SigmaSharp (factor area derivatives output components cancel divide_num)
open SigmaThreeMin (Step)
variable {M T : ℕ → ℕ}
variable {G : IntermediateField (constants l) (U u)}
open SigmaBand (margin)
variable {X Y D H : U u}
open SigmaPackBox (Low Fit width controlled)
open SigmaJoint (rel scalar)
open SigmaCombine (Budget both debt)
open SigmaCorrespondence (phi)
variable {B K : ℕ → ℕ} {k : ℕ} {ε : ℝ}
open SigmaCombine (triple ok)
open SigmaOrbit (boundedHeight)
variable {α β γ : ℝ} {f g h : U u}
open SigmaPlace (invertible nat_place oust)
variable {A₀ A₁ A₂ A₃ : U u}
open SigmaJacobianPlane (plane plane_act coord eval_coord)
open SigmaBracketBound (fieldAt)
open SigmaOrbit (piece)
variable {L₀ : Set (U u)}

structure Chart {u : Ultrafilter ℕ} {N : ℕ → ℕ} (l : Tendsto N u atTop)
    (a q r b : ℕ → ℕ) (x y t : U u) (S : Set (U u)) : Prop where
  fin : S.Finite
  subset : S⊆(constants l:Set (U u)) ∪ Set.range (pair u a q)
  ma : variableAt u a∈fieldAt S
  mq : variableAt u q∈fieldAt S
  mr : variableAt u r∈fieldAt S
  mb : variableAt u b∈fieldAt S
  mx : x∈fieldAt S
  my : y∈fieldAt S
  mt : t∈fieldAt S

lemma present (v : Window a q r b P Q) (j : Fork l a q x y t) :
    ∃ S,Chart l a q r b x y t S := by
  obtain ⟨R,i,h,g,r₀⟩ := SigmaTables.presentation (mem_acl.mp v.next)
  obtain ⟨B,b₀,_,b₁,b₂⟩ := SigmaTables.presentation (mem_acl.mp v.output)
  obtain ⟨X,x₀,_,x₁,x₂⟩ := SigmaTables.presentation (mem_acl.mp j.first.1)
  obtain ⟨Y,y₀,_,y₁,y₂⟩ := SigmaTables.presentation (mem_acl.mp j.second.1)
  let S := insert t (R ∪ B ∪ X ∪ Y)
  have inc {T : Set (U u)} (s : T⊆S) : fieldAt T≤fieldAt S :=
    acl_mono (adjoin.mono ℚ _ _ s)
  have h₀ : fieldAt R≤fieldAt S := inc (by unfold S;grind)
  have z (k : Bool) : pair u a q k∈fieldAt S :=
    h₀ (le_acl _ (subset_adjoin ℚ R (h ⟨k,rfl⟩)))
  refine ⟨S,⟨(((i.union b₀).union x₀).union y₀).insert t,?_,z true,z false,h₀ r₀,
    inc (T:=B) (by unfold S;grind) b₂,inc (T:=X) (by unfold S;grind) x₂,
    inc (T:=Y) (by unfold S;grind) y₂,le_acl _ (subset_adjoin ℚ S (Set.mem_insert _ _))⟩⟩
  exact Set.insert_subset (Or.inl j.scale)
    (Set.union_subset (Set.union_subset (Set.union_subset g b₁) x₁) y₁)

#print axioms present
end
end SigmaBorder
