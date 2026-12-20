import SigmaCombineThree
import SigmaCombineBilinear

/-! Three area denominators can be cleared without increasing the exponent. -/

namespace SigmaCombine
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
open SigmaJoint (joint row joint_pos)
variable {B C : ℕ → ℕ} {f : ℕ → ℕ → ℕ}

theorem joint_budget {z v w : U u} (f : Window a q r b P Q) (e : margin u N η a q r)
    (p : 0 ≤ η) (g : ok l a q x) (h : ok l a q y) (j : ok l a q z)
    (i : ok l a q v) (m : ok l a q w) :
    Budget u N η (triple (jac P Q (variableAt u r) x v)
      (jac P Q (variableAt u r) y v) (jac P Q (variableAt u r) z w)) := by
  apply interpolate (a:=jac P Q (variableAt u r) x w)
    (b:=jac P Q (variableAt u r) y w) (c:=jac P Q (variableAt u r) z v) l p
  intro s
  rw [←right,←right,←right]
  apply three l p
  intro j₁ j₂
  rw [←left,←left]
  exact budget f e p ((g.slope h j₁).slope j j₂) (i.slope m s)

theorem common {z v w : U u} (f : Window a q r b P Q) (e : margin u N η a q r)
    (p : 0 ≤ η) (k : η < δ) (g : ok l a q x) (h : ok l a q y) (j : ok l a q z)
    (i : ok l a q v) (m : ok l a q w) :
    ∃ D : ℕ → ℕ,(∀ᶠ i in u,0 < D i ∧ log (D i) ≤ δ*rate N i) ∧
      variableAt u D*jac P Q (variableAt u r) x v∈regular l ∧
      variableAt u D*jac P Q (variableAt u r) y v∈regular l ∧
      ∀ᶠ i in u,((jac P Q (variableAt u r) z w).rep i).den ∣ D i := by
  have s := joint_budget f e p g h j i m δ k
  refine ⟨_,Eventually.and (.of_forall (triple_pos _ _ _)) s,
    SigmaJoint.clear l (.of_forall fun _ => ?_),SigmaJoint.clear l (.of_forall fun _ => ?_),
    .of_forall fun _ => ?_⟩
  · exact (Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_left _ _)
  · exact (Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_left _ _)
  exact Nat.dvd_lcm_right _ _

#print axioms joint_budget
#print axioms common
end
end SigmaCombine
