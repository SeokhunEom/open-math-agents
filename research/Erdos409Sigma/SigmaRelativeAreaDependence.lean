import SigmaFractionalScalar
import SigmaFractionalDependent

/-! One alternative anywhere confines every volume ratio to a single field of transcendence degree one. -/

namespace SigmaRelativeArea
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
open SigmaCombine (ok)
open SigmaBand (den_small)
variable {L : IntermediateField (constants l) (U u)}
variable (f g h : Patch L η)
variable {f} (e : Other f x y t)
include e

theorem Other.dependent (p : 0 ≤ η) (k : η < δ) (d : 2*δ < 1) :
    IsAlgebraic (adjoin (constants l) {y}) (f.ratio g) := by
  obtain ⟨w,m,M,u₀,s⟩ := e.first g p k
  obtain ⟨v,n,T,a,b⟩ := e.second g p k m u₀
  obtain ⟨i,j,z,h⟩ := (SigmaFractional.scalar e.yL (f.member g) e.var m n u₀ a).resolve_right
    (f.nonzero g)
  apply h
  exact SigmaFractional.dependent f.window (f.mem.mpr i) (f.mem.mpr j) z d rfl rfl s b
    (.of_forall fun _ => Rat.den_pos _)

theorem Other.all (p : 0 ≤ η) (k : η < δ) (d : 2*δ < 1) :
    IsAlgebraic (adjoin (constants l) {y}) (g.ratio h) := by
  rw [g.chain f h]
  apply mem_acl.mp
  have t := mem_acl.mpr (e.dependent g p k d)
  have v := mem_acl.mpr (e.dependent h p k d)
  rw [←show (f.ratio g)⁻¹=g.ratio f from inv_eq_of_mul_eq_one_right (f.inverse g)]
  exact mul_mem (inv_mem t) v

#print axioms Other.dependent
#print axioms Other.all
end
end SigmaRelativeArea
