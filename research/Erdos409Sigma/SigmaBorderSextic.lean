import SigmaBorderCubic

/-! The last factor of the discriminant is everywhere positive over the rationals. -/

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

lemma positive (t : ℚ) : 0<sextic t := by
  have e : 2*sextic t=3*(t^3-t^2)^2+3*(t-1)^2+5*(t^2+t)^2+
      3*t^6+12*t^4+12*t^2+3 := by unfold sextic;ring
  have : 0<2*sextic t := by rw [e];positivity
  linarith only [this]

lemma no_sextic (t : U u) : sextic t≠0 := by
  have g : liftQ u (sextic t.rep)≠0 := by
    apply mk_ne_zero.mpr
    filter_upwards with i
    exact (positive (t.rep i)).ne'
  simp only [sextic,map_add,map_sub,map_mul,map_pow,map_ofNat,mk_rep] at g
  exact g

lemma no_phi (t : U u) : phi t≠0 := SigmaAffine.no_phi t

lemma no_disc (n : t≠0) (e : t+1≠0) :
    disc (t^2*(t+1)) (t*(t+1)^2) ((t+1)*phi t) (phi t) ≠0 := by
  rw [disc_twist]
  exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ n)
    (pow_ne_zero _ e)) (no_phi t)) (no_sextic t))

#print axioms positive
#print axioms no_sextic
#print axioms no_phi
#print axioms no_disc
end
end SigmaBorder
