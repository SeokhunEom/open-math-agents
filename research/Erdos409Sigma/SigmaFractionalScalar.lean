import SigmaRelativeAreaSecond

/-! Algebraic dependence descends from a scaled area multiplied by a nonconstant coordinate. -/

namespace SigmaFractional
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
open SigmaPlace (Window place mem_place prime_nz clear_mk)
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
open SigmaJoint (rel scalar)
open SigmaCorrespondence (phi)
open SigmaTableFactor (signed constant)
variable {Y₀ : ℕ → ℕ}
open SigmaAlternate (integer SmallInt)
variable {a₀ b₀ : ℚ} {Y₁ : ℕ → ℕ}

lemma scalar {B : IntermediateField (constants l) (U u)}
    (i : y∈B) (j : H∈B) (v : y ∉ constants l)
    (e : w∈constants l) (g : s∈constants l)
    (h : y=w*x) (k : x*H=s*t) :
    x∈B ∧ t∈B ∧ x∉constants l ∧
    (IsAlgebraic (adjoin (constants l) {x}) t → IsAlgebraic (adjoin (constants l) {y}) H) ∨
      H=0 := by
  by_cases n : H=0
  · exact Or.inr n
  have a : y≠0 := fun z => v (z.symm ▸ zero_mem _)
  have b : w*x≠0 := h ▸ a
  have m := left_ne_zero_of_mul b
  have r := right_ne_zero_of_mul b
  have z : s≠0 := left_ne_zero_of_mul (k ▸ mul_ne_zero r n : s*t≠0)
  have f : w⁻¹*y=x := by rw [h,inv_mul_cancel_left₀ m]
  have d : s⁻¹*(x*H)=t := by rw [k,inv_mul_cancel_left₀ z]
  have u₁ : x∈B := f ▸ mul_mem (B.algebraMap_mem ⟨_,inv_mem e⟩) i
  have u₂ : t∈B := d ▸ mul_mem (B.algebraMap_mem ⟨_,inv_mem g⟩) (mul_mem u₁ j)
  refine Or.inl ⟨u₁,u₂,fun q => v (h.symm ▸ mul_mem e q),?_⟩
  intro o
  let K := adjoin (constants l) {y}
  have v₀ : x∈K := f ▸ mul_mem (K.algebraMap_mem ⟨_,inv_mem e⟩) (mem_adjoin_simple_self _ _)
  have r₁ : IsAlgebraic K t := by
    apply isAlgebraic_iff_deriv_zero.mpr
    intro D
    exact deriv_zero_of_isAlgebraic_adjoin o (D:=D.restrictScalars (constants l))
      (fun x h => D.map_algebraMap ⟨x,Set.mem_singleton_iff.mp h ▸ v₀⟩)
  change IsAlgebraic K H
  rw [←show x⁻¹*(s*t)=H by rw [←k,inv_mul_cancel_left₀ r]]
  apply mem_acl.mp
  have z₀ : x ∈ acl K := K.le_acl v₀
  have z₁ : s ∈ acl K := (acl K).algebraMap_mem ⟨_,g⟩
  exact mul_mem (inv_mem z₀) (mul_mem z₁ (mem_acl.mpr r₁))

#print axioms scalar
end
end SigmaFractional
