import SigmaThirdExtremal

/-! Restriction of a Jacobian to a direction fixing a source base. -/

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
variable {α β γ : ℝ} {f g : U u} {R D₁ D₂ : Partial l} {n : ℕ}

def traceAlong (P Q : Partial l) (q z : ℕ → ℕ) (y : U u) : Partial l :=
  (phi (variableAt u q)*variableAt u z) • (Q y • P - P y • Q)

lemma along (P Q : Partial l) (q z : ℕ → ℕ) (x y : U u) :
    traceAlong P Q q z y x = cut P Q q z x y := by
  simp only [traceAlong,cut,Derivation.smul_apply,Derivation.sub_apply,smul_eq_mul]
  ring

lemma diag (P Q : Partial l) (q z : ℕ → ℕ) (x : U u) :
    traceAlong P Q q z x x=0 := by rw [along,cut,mul_comm (Q x),sub_self,mul_zero]

lemma chain_rule (D : Partial l) (s : ∀ᶠ i in u,Step (N i) (q i) (a i) (r i) (b i))
    (k : D (variableAt u q)=0) :
    D (variableAt u a)*phi (variableAt u q) =
      variableAt u r*(variableAt u r*D (variableAt u b)+
        2*variableAt u b*D (variableAt u r)) := by
  have e := congrArg D (SigmaBracketBound.step s)
  simp only [sq,map_add,Derivation.map_one_eq_zero,Derivation.leibniz,k,smul_eq_mul] at e
  unfold SigmaCorrespondence.phi
  linear_combination -e

#print axioms along
#print axioms diag
#print axioms chain_rule
end
end SigmaThird
