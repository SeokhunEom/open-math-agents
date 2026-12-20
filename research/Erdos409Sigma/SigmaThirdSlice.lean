import SigmaThirdMultiplier

/-! The two-dimensional slice of a three-dimensional Jacobian with the middle square base fixed. -/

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

def cut (P Q : Partial l) (q z : ℕ → ℕ) (x y : U u) :=
  phi (variableAt u q)*variableAt u z * (P x * Q y - Q x * P y)

abbrev move (P : Partial l) (z : ℕ → ℕ) := variableAt u z • P

structure Slice {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
    (q b r z c : ℕ → ℕ) (P Q : Partial l) (G : IntermediateField (constants l) (U u)) :
    Prop where
  step : ∀ᶠ i in u,Step (N i) (r i) (b i) (z i) (c i)
  pp : ∀ᶠ i in u,(q i).Prime
  mq : variableAt u q∈G
  mr : variableAt u r∈G
  mz : variableAt u z∈G
  mc : variableAt u c∈G
  keep : ∀ x∈G,P x∈G
  db : P (variableAt u b)=1
  dq : Q (variableAt u q)=1
  dr : P (variableAt u r)=0
  qr : Q (variableAt u r)=0
  qb : Q (variableAt u b)=0
  co : Function.Commute P Q
  qsize : Order u N 1 (variableAt u q)
  zsize : Order u N 1 (variableAt u z)
  reg : ∀ x∈G,∀ y∈G,x∈regular l → y∈regular l → cut P Q q z x y∈regular l
  size : ∀ x∈G,x∈regular l → ∀ α : ℝ,0≤α → Scale u N α x →
    Scale u N (α+1) (cut P Q q z x (variableAt u q))

lemma move_apply (P : Partial l) (z : ℕ → ℕ) (x : U u) :
    move P z x=variableAt u z*P x := by rw [move,Derivation.smul_apply,smul_eq_mul]

lemma depart (h : Q x=0) (y : U u) :
    cut P Q q z x y=move P z x*phi (variableAt u q)*Q y := by
  rw [cut,h,move_apply];ring

#print axioms move_apply
#print axioms depart
end
end SigmaThird
