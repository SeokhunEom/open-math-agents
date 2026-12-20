import SigmaCleanDenominator

/-! Specialize the two algebraic identities simultaneously at rational representatives. -/

namespace SigmaClean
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
open SigmaPlace (Window place mem_place prime_nz clear_mk)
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

lemma step (h : SigmaCorrespondence.Step (variableAt u a/t^2) (t*variableAt u q) x y) :
    ∀ᶠ i in u,x.rep i*y.rep i^2+1=((a i:ℚ)/t.rep i^2+1)*
      ((t.rep i*q i)^2+t.rep i*q i+1) := by
  have div (f g : ℕ → ℚ) : liftQ u (f/g)=liftQ u f/liftQ u g := mk_div f g
  unfold SigmaCorrespondence.Step phi at h
  rw [←mk_rep x,←mk_rep y,←mk_rep t] at h
  simp only [variableAt,←map_one (liftQ u),←map_pow,←map_mul,←div,←map_add] at h
  filter_upwards [mk_eq_mk.mp h] with i e
  simpa only [Pi.add_apply,Pi.mul_apply,Pi.pow_apply,Pi.one_apply,Pi.div_apply] using e

lemma evaluate (M : ℕ → ℕ)
    (h : ((variableAt u a+t^2)*(y*X+2*x*Y)-variableAt u M*variableAt u r*x*y)*y =
      variableAt u M*variableAt u r) :
    ∀ᶠ i in u,expr (a i) (r i) (M i) (t.rep i) (x.rep i) (y.rep i) (X.rep i) (Y.rep i)
      * y.rep i= ((M i*r i:ℕ):ℚ) := by
  rw [←mk_rep x,←mk_rep y,←mk_rep t,←mk_rep X,←mk_rep Y] at h
  simp only [variableAt,←map_ofNat (liftQ u),←map_pow,←map_mul,←map_add,←map_sub] at h
  filter_upwards [mk_eq_mk.mp h] with i e
  simpa only [expr,Pi.add_apply,Pi.mul_apply,Pi.pow_apply,Pi.ofNat_apply,Pi.sub_apply,Nat.cast_mul] using e

#print axioms step
#print axioms evaluate
end
end SigmaClean
