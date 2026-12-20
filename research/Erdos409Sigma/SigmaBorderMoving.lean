import SigmaBorderSquare

/-! A unit value of a two-term expression detects the nonvanishing of a logarithmic second derivative. -/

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

lemma move_at (l : Tendsto N u atTop) (p : ∀ᶠ i in u,(r i).Prime)
    (h : ∀ᶠ i in u,N i≤r i) (e : variableAt u r*f+g*t=x)
    (n : x≠0) (i : x⁻¹∈place u r)
    (a : f∈regular l) (b : g∈regular l) (k : t∈regular l) (m : w∈regular l) :
    variableAt u r*w≠t^2 := by
  intro s
  have c : x^2/variableAt u r∈place u r :=
    enter l p h (square_clear (prime_nz p) (nat_mem l _) a b k m e.symm s)
  apply oust p (pow_ne_zero _ n) c
  rw [←inv_pow]
  exact pow_mem i _

lemma Window.phi_b (v : Window a q r b P Q) :
    (phi (variableAt u q))⁻¹∈place u b := by
  have i : variableAt u (SigmaThreeMin.phi ∘ q) = phi (variableAt u q) :=
    SigmaTwoPartials.phi_lift ..
  rw [←i]
  exact SigmaPlace.nat_inverse (v.step.mono fun _ t => t.unit_b.1.symm)
    (.of_forall fun _ => by simp [SigmaThreeMin.phi])

lemma Window.phi_r (v : Window a q r b P Q) :
    (phi (variableAt u q))⁻¹∈place u r := by
  have i : variableAt u (SigmaThreeMin.phi ∘ q) = phi (variableAt u q) :=
    SigmaTwoPartials.phi_lift ..
  rw [←i]
  exact SigmaPlace.nat_inverse (v.step.mono fun _ t => t.unit_b.2.symm)
    (.of_forall fun _ => by simp [SigmaThreeMin.phi])

#print axioms move_at
#print axioms Window.phi_b
#print axioms Window.phi_r
end
end SigmaBorder
