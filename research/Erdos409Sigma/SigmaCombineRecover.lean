import SigmaAlternateException

/-! Recover both coordinate denominators from a pair of integral slopes. -/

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

def debt (x : U u) := fun i => (x.rep i).den

lemma pos (x : U u) (i : ℕ) : 0 < debt x i := Rat.den_pos _

lemma lin (x y : U u) (j : ℕ) :
    ∀ᶠ i in u,(x+(j:U u)*y).rep i = row (x.rep i) (y.rep i) j := by
  have a := mk_rep (x+(j:U u)*y)
  conv_rhs at a => rw [←mk_rep x,←mk_rep y,←map_natCast (liftQ u),←map_mul,←map_add]
  filter_upwards [mk_eq_mk.mp a] with i w
  rw [w,Pi.add_apply,Pi.mul_apply,Pi.natCast_apply]
  rfl

lemma recover (x y : U u) {i j : ℕ} (h : i < j)
    (a : ∀ᶠ s in u,debt (x+(i:U u)*y) s ∣ B s)
    (b : ∀ᶠ s in u,debt (x+(j:U u)*y) s ∣ C s) :
    ∀ᶠ s in u,Nat.lcm (debt x s) (debt y s) ∣ (j-i)*Nat.lcm (B s) (C s) := by
  filter_upwards [lin x y i,lin x y j,a,b] with s w v k t
  unfold debt at k t
  rw [w] at k
  rw [v] at t
  exact (SigmaJoint.two _ _ h).trans (mul_dvd_mul_left _ (Nat.lcm_dvd
    (k.trans (Nat.dvd_lcm_left _ _)) (t.trans (Nat.dvd_lcm_right _ _))))

#print axioms recover
end
end SigmaCombine
