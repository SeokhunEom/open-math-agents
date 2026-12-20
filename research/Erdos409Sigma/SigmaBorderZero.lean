import SigmaBorderSeparation
import SigmaBorderSlow

/-! The derivative cannot have positive valuation unless it vanishes identically. -/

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

lemma factor_unit {R : Subring (U u)} (h : x*y=t) (n : t≠0) (k : y∈R) (w : t⁻¹∈R) :
    x⁻¹∈R := by
  subst t
  have b := right_ne_zero_of_mul n
  convert mul_mem k w using 1
  rw [mul_inv_rev,←mul_assoc,mul_inv_cancel₀ b,one_mul]

lemma Window.vanish (v : Window a q r b P Q)
    (s : rel P r (variableAt u r)/variableAt u r∈place u r) :
    rel P r (variableAt u r)=0 := by
  have a := v.reg s v.rq
  have n := prime_nz v.prime
  rw [mul_comm] at a
  have k : rel P r (variableAt u r)∈place u r := by
    convert mul_mem s (SigmaPlace.nat_place u r r) using 1
    rw [div_mul_cancel₀ _ n]
  have j := divide_reg v.prime a (by rwa [mul_div_cancel_right₀ _ n])
  rw [mul_div_cancel_right₀ _ n] at j
  exact (high_nat v.big_r (l.eventually (eventually_gt_atTop 0))).force (divide_reg v.prime j s)
    (v.slow s) zero_lt_one n

#print axioms factor_unit
#print axioms Window.vanish
end
end SigmaBorder
