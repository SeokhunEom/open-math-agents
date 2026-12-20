import SigmaCrossGrowthTight

/-! Absolute values of fixed integral linear combinations at a common exponent. -/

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

lemma arch {x : ℝ} (e : log x≤α) : |x|≤Real.exp α :=
  (Real.le_exp_log _).trans (Real.exp_le_exp.mpr ((Real.log_abs x).le.trans e))

lemma from_exp {x : ℝ} (a : 0≤α) (h : |x|≤Real.exp α) : log x≤α := by
  by_cases n : x=0
  · rwa [n,Real.log_zero]
  rw [←Real.log_abs]
  exact (Real.log_le_iff_le_exp (abs_pos.mpr n)).mpr h

lemma linear {x y z : ℝ} {j : ℕ} (a : 0≤α) (i : log x≤α) (k : log y≤α)
    (s : |z|≤|x|+j*|y|) :
    log z≤log (j+1:ℝ)+α := by
  have h : 0≤log (j+1:ℝ) := Real.log_nonneg (by simp)
  apply from_exp (add_nonneg h a)
  rw [Real.exp_add,Real.exp_log (by positivity)]
  have := mul_le_mul_of_nonneg_left (arch k) (Nat.cast_nonneg (α:=ℝ) j)
  linarith only [this,s,arch i]

lemma combine {x y : ℚ} (j : ℕ) (a : 0≤α)
    (i : log (x:ℝ)≤α) (k : log (y:ℝ)≤α) :
    log ((SigmaJoint.row x y j:ℚ):ℝ)≤log (j+1:ℝ)+α := by
  apply linear a i k
  unfold SigmaJoint.row
  push_cast
  simpa only [abs_mul,Nat.abs_cast] using abs_add_le (x:ℝ) ((j:ℝ)*y)

lemma recover {x y : ℚ} (j : ℕ) (a : 0≤α)
    (i : log ((SigmaJoint.row x y j:ℚ):ℝ)≤α) (k : log (y:ℝ)≤α) :
    log (x:ℝ)≤log (j+1:ℝ)+α := by
  apply linear a i k
  unfold SigmaJoint.row
  push_cast
  simpa only [abs_mul,Nat.abs_cast,add_sub_cancel_right] using
    abs_sub ((x:ℝ)+(j:ℝ)*y) ((j:ℝ)*y)

#print axioms arch
#print axioms from_exp
#print axioms linear
#print axioms combine
#print axioms recover
end
end SigmaBorder
