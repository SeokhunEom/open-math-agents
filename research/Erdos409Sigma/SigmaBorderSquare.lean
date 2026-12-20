import SigmaBorderInputs
import SigmaBorderMotion

/-! A multiple of a square root of a principal factor has square divisible by that factor. -/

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

lemma square_clear (p : y≠0) (i : y∈regular l) (j : f∈regular l)
    (m : g∈regular l) (v : h∈regular l) (k : w∈regular l)
    (e : x=y*f+g*h) (s : y*w=h^2) : x^2/y∈regular l := by
  have t : x^2/y = y*f^2+2*f*g*h+g^2*w := by
    rw [div_eq_iff p,e]
    linear_combination -g^2*s
  rw [t]
  exact add_mem (add_mem (mul_mem i (pow_mem j _)) (mul_mem (mul_mem
    (mul_mem (by simp) j) m) v)) (mul_mem (pow_mem m _) k)

lemma Window.no_square (v : Window a q r b P Q) (s : y⁻¹∈place u r)
    (k : High u N 1 y) : variableAt u r^2/y∉regular l := by
  intro h
  rw [sq] at h
  have a := remove v v.rq.2 h s
  have b := remove (D:=1) v (one_mem _) (by rwa [one_mul]) s
  exact one_ne_zero (k.force b (scale_base (l:=l) (one_mem _)) zero_lt_one
    (k.nz l zero_lt_one))

lemma reg_cross (p : ∀ᶠ i in u,(b i).Prime)
    (j : Scale u N 1 y) (n : y≠0) (s : y∈regular l)
    (k : High u N 2 (variableAt u b)) : y⁻¹∈place u b := by
  by_contra e
  apply n
  exact k.force (fall_reg p e s) j (by norm_num) (prime_nz p)

#print axioms square_clear
#print axioms Window.no_square
#print axioms reg_cross
end
end SigmaBorder
