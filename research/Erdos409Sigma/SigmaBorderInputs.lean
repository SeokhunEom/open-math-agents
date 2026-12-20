import SigmaBorderClosure
import SigmaBorderExact

/-! The rescaled first and second inputs and the alternative cofactor attain their exponents. -/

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

variable (v : Extension a q r b z c P Q) (j : Fork l a q x y t)
include v j

lemma Extension.input : Order u N 2 (variableAt u a/t^2+1) := by
  have i : Order u N 2 (variableAt u a) := ⟨(v.ab j).1,size_nat v.factors.1⟩
  have h := order_base (inv_mem (pow_mem j.small 2)) (inv_ne_zero (pow_ne_zero _ j.nz))
  rw [div_eq_mul_inv]
  exact (i.mul h (i.1.nz l (by norm_num)) (inv_ne_zero (pow_ne_zero _ j.nz))
    (by norm_num : (2:ℝ)+0=2)).add l (scale_base (l:=l) (one_mem _)) le_rfl (by norm_num)

lemma Extension.middle : Order u N 1 (t*variableAt u q) := by
  have i : Order u N 1 (variableAt u q) :=
    ⟨high_nat (v.step.mono fun _ k => k.src.lq.le) (v.step.mono fun _ k => k.src.scale),v.qa j⟩
  exact (order_base j.small j.nz).mul i j.nz (i.1.nz l zero_lt_one) (by norm_num)

lemma Extension.output_size : Order u N 2 x := by
  have m := v.input j
  have n := (v.middle j).phi l
  have i := m.mul n (m.1.nz l (by norm_num)) (n.1.nz l (by norm_num)) (by norm_num : (2:ℝ)+2=4)
  have e := j.eq
  unfold SigmaCorrespondence.Step at e
  rw [←e] at i
  have d := i.add l (scale_base (l:=l) (neg_mem (one_mem _))) le_rfl (by norm_num)
  rw [add_neg_cancel_right] at d
  have k : Order u N 1 y := ⟨j.high,v.size_y j⟩
  have z := j.high.nz l zero_lt_one
  rw [sq] at d
  exact d.remove l (k.mul k z z (by norm_num : (1:ℝ)+1=2)) (by norm_num) (by norm_num)

#print axioms Extension.input
#print axioms Extension.middle
#print axioms Extension.output_size
end
end SigmaBorder
