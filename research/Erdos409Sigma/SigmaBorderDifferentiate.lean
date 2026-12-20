import SigmaBorderInitial
import SigmaBorderCubic

/-! Divisibility by the square of the outgoing prime forces the first derivative to vanish there. -/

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

lemma Window.drop (v : Window a q r b P Q)
    (i : x∈belongs l a q) (e : x/variableAt u r^2 ∈ regular l) :
    tangent r P Q x/variableAt u r∈place u r := by
  have f := v.pole v.rq (show ok l a q (x/variableAt u r^2) from
    ⟨div_mem i (pow_mem v.next _),e⟩)
  have d : tangent r P Q (variableAt u r) = 0 := by
    rw [tangent,SigmaJacobianPlane.eval_coord,mul_comm (Q (variableAt u r)),sub_self,mul_zero]
  have g : tangent r P Q (variableAt u r^2)=0 := by
    rw [sq,Derivation.leibniz,d,smul_zero,add_zero]
  rw [jac,←SigmaJacobianPlane.eval_coord] at f
  change variableAt u r * (tangent r P Q (x/variableAt u r^2))∈place u r at f
  rw [div_eq_mul_inv,Derivation.leibniz,Derivation.leibniz_inv,g,smul_zero,smul_zero,
    zero_add,smul_eq_mul] at f
  convert f using 1
  field_simp [prime_nz v.prime]

lemma Extension.derivative (v : Extension a q r b z c P Q)
    (i : x∈belongs l a q) (e : x/variableAt u r^2∈regular l) (s : y∈place u r)
    (g : tangent r P Q x=y*tangent r P Q (variableAt u q)) :
    y/variableAt u r∈place u r := by
  by_cases n : y=0
  · rw [n,zero_div];exact zero_mem _
  apply fall_mem v.prime _ s
  intro h
  apply v.test
  have w := v.drop i e
  rw [g,mul_div_assoc] at w
  simpa only [inv_mul_cancel_left₀ n] using mul_mem h w

#print axioms Window.drop
#print axioms Extension.derivative
end
end SigmaBorder
