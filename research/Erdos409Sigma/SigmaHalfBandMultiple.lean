import SigmaHalfBandUnit

/-! Dividing a table-integral witness by its nonzero table coefficient preserves all chart memberships. -/

namespace SigmaHalfBand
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
open SigmaBand (dependent local_unit regular_Q precise)
open SigmaAlternate (SmallInt)
variable {β : ℝ}

lemma unscale {B : IntermediateField (constants l) (U u)}
    (i : x∈B) (e : x∉constants l) (g : t∈constants l) (h : x=t*y) :
    y∈B ∧ y∉constants l := by
  have r : t≠0 := fun v => e (by rw [h,v,zero_mul];exact zero_mem _)
  have u₁ : t⁻¹*x=y := by rw [h,inv_mul_cancel_left₀ r]
  exact ⟨u₁ ▸ mul_mem (B.algebraMap_mem ⟨_,inv_mem g⟩) i,fun w => e (h.symm ▸ mul_mem g w)⟩

lemma multiple (f : Window a q r b P Q) (m : margin u N η a q r) (k₀ : η < δ) (cr : cap u N r)
    (g : Window b r z c P₁ Q₁) (o : margin u N η b r z) (cb : cap u N b)
    (v : variableAt u r∈bounded l) (s : x∈fractions l a q)
    (i : x∈belongs l a q) (j : x∈belongs l b r) (d : 2*δ<1)
    (h : ∃ c∈constants l,∃ b : U u,SmallInt u N δ b ∧ x=c*b)
    (e : x∉constants l) (k : IsAlgebraic (adjoin (constants l) {x}) y) :
    y∈place u r := by
  obtain ⟨t,w,b,h,p⟩ := h
  obtain ⟨q,a⟩ := unscale s e w p
  apply integral f m k₀ cr g o cb v q (unscale i e w p).1 (unscale j e w p).1 d h a
  have r : x∈adjoin (constants l) {b} := by
    rw [p]
    exact mul_mem ((adjoin (constants l) {b}).algebraMap_mem ⟨t,w⟩) (mem_adjoin_simple_self _ _)
  apply mem_acl.mp
  exact acl_mono (adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr r)) (mem_acl.mpr k)

#print axioms unscale
#print axioms multiple
end
end SigmaHalfBand
