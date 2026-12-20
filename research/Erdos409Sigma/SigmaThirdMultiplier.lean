import SigmaThirdPowers
import SigmaThirdCyclo

/-! Extract a regular first integral from a vector field divisible by the cyclotomic factor. -/

namespace SigmaThird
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

open SigmaBorder (High Scale subpower Order phi_nz base_reg enter 
    no_phi high_nat scale_base frozen_div frozen_phi budget_height level)
variable {α β γ : ℝ} {f g h : U u} {R D₁ D₂ : Partial l} {n : ℕ}

lemma regular_speed (q₀ : variableAt u q∈G)
    (p : Scale u N 1 (variableAt u q))
    (d : Q (variableAt u q)=1) (m : x∈G) (w : Q x=0)
    (e : ∀ y∈G,y∈regular l → x*phi (variableAt u q)*Q y∈regular l) :
    x∈regular l := by
  have a : variableAt u q∈ regular l := nat_mem l _
  have i := e _ q₀ a
  rw [d,mul_one] at i
  apply certain _ (cyclo_cost p l) (phi_nz u q)
  intro n
  induction n with
  | zero =>
    rw [pow_zero,one_mul]
    exact SigmaBorder.phi_reg a
  | succ n ih =>
    have k := e _ (mul_mem (pow_mem m n)
      (show phi (variableAt u q)∈G from add_mem (add_mem (pow_mem q₀ _) q₀) (one_mem _))) ih
    rw [Derivation.leibniz,Derivation.leibniz_pow,w,smul_zero,smul_zero,smul_zero,
      add_zero,smul_eq_mul,phi_der Q d] at k
    apply divided l
    have b : (2:U u)∈regular l := by simp
    convert sub_mem (mul_mem (mul_mem (by simp : (4:U u)∈regular l) i) ih)
      (mul_mem k (add_mem (mul_mem b a) (one_mem _))) using 1
    unfold SigmaCorrespondence.phi
    ring

#print axioms regular_speed
end
end SigmaThird
