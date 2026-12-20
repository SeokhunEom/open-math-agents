import SigmaJointScalar
import SigmaJointIntegral

/-! The total denominator bound extends to the table ring up to table factors. -/

namespace SigmaJoint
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

theorem common (f : Window a q r b P Q) (e : margin u N η a q r)
    (g : x ∈ belongs l a q) (h : y ∈ belongs l a q)
    (t : x ∈ ringAt l) (v : y ∈ ringAt l) (p : 0 ≤ η) (k : η < δ) :
    ∃ D : ℕ → ℕ,(∀ᶠ i in u,0 < D i ∧ log (D i) ≤ δ*rate N i) ∧
      variableAt u D*rel P r x∈ringAt l ∧ variableAt u D*rel P r y∈ringAt l := by
  obtain ⟨c,s,n,z,w⟩ := scale t g
  obtain ⟨b,j,a,r₀,y₀⟩ := scale v h
  let D i := joint ((rel P r (c*x)).rep i) ((rel P r (b*y)).rep i)
  refine ⟨D,?_,unscale s n (clear l ?_),unscale j a (clear l ?_)⟩
  · filter_upwards [bound f e w y₀ z r₀ p k] with i b₀ using ⟨joint_pos _ _,b₀⟩
  · exact .of_forall fun _ => Nat.dvd_lcm_left _ _
  exact .of_forall fun _ => Nat.dvd_lcm_right _ _

#print axioms common
end
end SigmaJoint
