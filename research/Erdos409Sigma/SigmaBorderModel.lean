import SigmaBorderSpaces
import SigmaBorderParameters

/-! All moving variables realize the finite-dimensional two-transition obstruction. -/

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

lemma smem (p : 0≤α) (g : x∈fieldAt L₀) (j : x∈regular l) (e : Scale u N α x) :
    x∈space l L₀ α :=
  Submodule.subset_span ⟨g,budget_height l p j e⟩

set_option maxHeartbeats 800000 in
theorem Chart.realize (v : Extension a q r b z c P Q) (j : Fork l a q x y t)
    (S : Chart l a q r b x y t L₀) (h : Function.Commute P Q) :
    SigmaForkFlow.Model (plane (-(y*variableAt u r)) h) (space l L₀ 1) (space l L₀ 2)
      (variableAt u q) (variableAt u r) y (variableAt u b) x
      (variableAt u a+1) (variableAt u a/t^2+1) (phi (variableAt u q))
      (phi (t*variableAt u q)/t^2) (⟨t,j.scale⟩ : constants l) := by
  have p : (0:ℝ)≤2 := by norm_num
  have k : (1:U u)∈Base l := one_mem _
  refine ⟨S.act v j h,smem zero_le_one S.mq (qb l a q).2 (v.qa j),
    smem zero_le_one S.mr v.rq.2 (v.ra j),smem zero_le_one S.my j.second.2 (v.size_y j),
    smem p S.mb v.bq.2 (size_nat v.factors.2),
    smem p S.mx j.first.2 (v.output_size j).2,?_,?_,SigmaBracketBound.step v.step,j.eq,
    fun i => j.nz (congrArg Subtype.val i),no_phi _,div_ne_zero (no_phi _) (pow_ne_zero _ j.nz),
    frozen_phi _ (v.flat y),v.freeze j,v.left y,v.right j,v.move_b j,v.move_r j,v.vary j,v.moves j⟩
  · exact smem p (add_mem S.ma (one_mem _)) (add_mem (nat_mem l a) (one_mem _))
      ((size_nat v.factors.1).add l p ((scale_base k).up p))
  have b : variableAt u a/t^2∈regular l := by
    rw [div_eq_mul_inv]
    exact mul_mem (nat_mem l a) (base_reg (inv_mem (pow_mem j.small 2)))
  exact smem p (add_mem (div_mem S.ma (pow_mem S.mt 2)) (one_mem _))
    (add_mem b (one_mem _)) (v.input j).2

#print axioms smem
#print axioms Chart.realize
end
end SigmaBorder
