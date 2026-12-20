import SigmaBorderPresentation
import SigmaBorderUnits

/-! Extract one exact factor of the initial prime in the normalized residual. -/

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

lemma residual {a b q r : U u}
    (s : SigmaCorrespondence.Step a q b r)
    (e : SigmaCorrespondence.Step (a/t^2) (t*q) x y) (n : t≠0) :
    x*y^2-(phi (t*q)/t^2/phi q)*(b*r^2)=
      q*((twist t q*(t-1))/(t^2*phi q)) := by
  unfold SigmaCorrespondence.Step at e s
  have i := no_phi q
  have j : x*y^2*t^2+t^2=(a+t^2)*phi (t*q) := by
    field_simp at e
    linear_combination e
  field_simp
  linear_combination phi q*j - phi (t*q)*s + term_twist t q

lemma Window.single (v : Window a q r b P Q) (j : Fork l a q x y t) :
    SigmaForkFlow.Single (place u q)
      (x*y^2-(phi (t*variableAt u q)/t^2/phi (variableAt u q))*
        (variableAt u b*variableAt u r^2)) := by
  have p := v.step.mono fun _ h => h.src.qp
  have h := v.step.mono fun _ h => h.src.lq.le
  have i := invert l p h (sub_mem j.small (one_mem _)) (sub_ne_zero.mpr j.diff)
  have n := invert l p h (pow_mem j.small 2) (pow_ne_zero 2 j.nz)
  rw [residual (SigmaBracketBound.step v.step) j.eq j.nz]
  exact prime_single p (inv_divide ((twist_unit l p h j.small).mul i)
    (n.mul (prime_plain p)))

#print axioms residual
#print axioms Window.single
end
end SigmaBorder
