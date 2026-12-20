import SigmaBorderIdentity

/-! Differentiate one more transition when the derivative of the intermediate prime is zero. -/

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

lemma Window.future (v : Window a q r b P Q)
    (h : ∀ᶠ i in u,Step (N i) (r i) (b i) (z i) (c i))
    (s : rel P r (variableAt u r)=0) :
    variableAt u z*(variableAt u z*(variableAt u r*rel P r (variableAt u c))
      +2*variableAt u c*(variableAt u r*rel P r (variableAt u z)))=
    phi (variableAt u q)*phi (variableAt u r) := by
  have t : P (variableAt u r)=0 := (mul_eq_zero.mp s).resolve_left (prime_nz v.prime)
  have w := congrArg P (SigmaBracketBound.step h)
  simp only [pow_two,map_add,Derivation.leibniz,smul_eq_mul,Derivation.map_one_eq_zero,t,
    add_zero,zero_add,mul_zero] at w
  rw [←v.identity,s]
  unfold rel SigmaCorrespondence.phi
  linear_combination variableAt u r^2*w

lemma phi_coprime (p : ∀ᶠ i in u,(z i).Prime) (m : ∀ᶠ i in u,z i%3=2) (q : ℕ → ℕ) :
    (phi (variableAt u q))⁻¹∈place u z := by
  have i : variableAt u (SigmaThreeMin.phi ∘ q) = phi (variableAt u q) :=
    SigmaTwoPartials.phi_lift ..
  rw [←i]
  apply SigmaPlace.nat_inverse
  · filter_upwards [p,m] with j a b using SigmaThreeMin.disjoint a b _
  exact .of_forall fun _ => by simp [SigmaThreeMin.phi]

lemma phi_nz (u : Ultrafilter ℕ) (q : ℕ → ℕ) : phi (variableAt u q)≠0 := by
  have i : variableAt u (SigmaThreeMin.phi ∘ q) = phi (variableAt u q) :=
    SigmaTwoPartials.phi_lift ..
  rw [←i]
  exact mk_ne_zero.mpr (.of_forall fun _ => Nat.cast_ne_zero.mpr (by simp [SigmaThreeMin.phi]))

#print axioms Window.future
#print axioms phi_coprime
#print axioms phi_nz
end
end SigmaBorder
