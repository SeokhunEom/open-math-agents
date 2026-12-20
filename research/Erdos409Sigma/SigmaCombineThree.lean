import SigmaCombineTriple

/-! Successive interpolation budgets three denominators by bounding ordinary linear combinations. -/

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

lemma pair_bound (l : Tendsto N u atTop) (p : 0 ≤ η)
    (h : ∀ j : ℕ,Budget u N η (debt (x+(j:U u)*y))) :
    Budget u N η (both x y) := by
  apply join l p (both_pos _ _) (fun _ => pos _) h
  exact fun _ _ e => recover x y e (.of_forall fun _ => dvd_rfl) (.of_forall fun _ => dvd_rfl)

lemma three {z : U u} (l : Tendsto N u atTop) (p : 0 ≤ η)
    (h : ∀ j k : ℕ,Budget u N η (debt (x+(j:U u)*y+(k:U u)*z))) :
    Budget u N η (triple x y z) := by
  let f (j : ℕ) := both (x+(j:U u)*y) z
  apply join (f:=f) l p (triple_pos _ _ _) (fun _ => both_pos _ _) (fun j => pair_bound l p (h j))
  intro i j e
  have r (k : ℕ) : ∀ᶠ s in u,debt (x+(k:U u)*y) s ∣ f k s :=
    .of_forall fun _ => Nat.dvd_lcm_left _ _
  filter_upwards [recover x y e (r i) (r j)] with t w
  exact Nat.lcm_dvd w (dvd_mul_of_dvd_right
    ((Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_left (f i t) (f j t))) _)

#print axioms three
end
end SigmaCombine
