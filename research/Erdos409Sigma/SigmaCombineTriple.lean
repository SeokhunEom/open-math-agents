import SigmaCombineRecover
import SigmaCombineBudget

/-! Recover three denominators even if the same interpolation parameter varies all three. -/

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

def both (x y : U u) := fun i => Nat.lcm (debt x i) (debt y i)
def triple (x y z : U u) := fun i => Nat.lcm (both x y i) (debt z i)

lemma both_pos (x y : U u) (i : ℕ) : 0 < both x y i :=
  Nat.pos_of_ne_zero (Nat.lcm_ne_zero (pos _ _).ne' (pos _ _).ne')

lemma triple_pos (x y z : U u) (i : ℕ) : 0 < triple x y z i :=
  Nat.pos_of_ne_zero (Nat.lcm_ne_zero (both_pos _ _ _).ne' (pos _ _).ne')

lemma interpolate {z a b c : U u} (l : Tendsto N u atTop) (p : 0 ≤ η)
    (h : ∀ j : ℕ,Budget u N η
      (triple (x+(j:U u)*a) (y+(j:U u)*b) (c+(j:U u)*z))) :
    Budget u N η (triple x y z) := by
  let f (j : ℕ) := triple (x+(j:U u)*a) (y+(j:U u)*b) (c+(j:U u)*z)
  apply join (f:=f) l p (triple_pos _ _ _) (fun _ => triple_pos _ _ _) h
  have s (j : ℕ) : ∀ᶠ i in u,debt (x+(j:U u)*a) i ∣ f j i :=
    .of_forall fun _ => (Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_left _ _)
  have v (j : ℕ) : ∀ᶠ i in u,debt (y+(j:U u)*b) i ∣ f j i :=
    .of_forall fun _ => (Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_left _ _)
  have w (j : ℕ) : ∀ᶠ i in u,debt (c+(j:U u)*z) i ∣ f j i :=
    .of_forall fun _ => Nat.dvd_lcm_right _ _
  intro i j e
  filter_upwards [recover x a e (s i) (s j),recover y b e (v i) (v j),
    recover c z e (w i) (w j)] with t r₁ r₂ r₃
  exact Nat.lcm_dvd (Nat.lcm_dvd ((Nat.dvd_lcm_left _ _).trans r₁)
    ((Nat.dvd_lcm_left _ _).trans r₂)) ((Nat.dvd_lcm_right _ _).trans r₃)

#print axioms interpolate
end
end SigmaCombine
