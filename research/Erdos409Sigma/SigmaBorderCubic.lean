import SigmaBorderTransverse

/-! The cubic discrepancy and its discriminant under translation. -/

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

section Cubic
variable {K₀ : Type} [CommRing K₀]

def cubic (a b c d x : K₀) := a*x^3+b*x^2+c*x+d
def slope (a b c x : K₀) := 3*a*x^2+2*b*x+c
def disc (a b c d : K₀) := b^2*c^2-4*a*c^3-4*b^3*d-27*a^2*d^2+18*a*b*c*d
def twist (t z : K₀) :=
  cubic (t^2*(t+1)) (t*(t+1)^2) ((t+1)*phi t) (phi t) z
def sextic (t : K₀) := 3*t^6-3*t^5+10*t^4+5*t^3+10*t^2-3*t+3

lemma translated (a b c d x : K₀) :
    disc a b c d=disc a (3*a*x+b) (slope a b c x) (cubic a b c d x) := by
  unfold disc slope cubic
  ring

lemma disc_twist (t : K₀) :
    disc (t^2*(t+1)) (t*(t+1)^2) ((t+1)*phi t) (phi t)=
      -(t^2*(t+1)^2*phi t*sextic t) := by
  unfold disc sextic SigmaCorrespondence.phi
  ring

lemma term_twist (t x : K₀) :
    (1+(t^2-1)*phi x)*phi (t*x)-t^2*phi x=twist t x*((t-1)*x) := by
  unfold twist cubic SigmaCorrespondence.phi
  ring
end Cubic

#print axioms translated
#print axioms disc_twist
#print axioms term_twist
end
end SigmaBorder
