import SigmaCapacityWindow

/-! A variable root degree permits arbitrarily small positive costs. -/

namespace SigmaCapacity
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
open SigmaClean (expr step evaluate inverse scale integral expr_bound cancel incompatible lower slopes reserve)

def length (e : ℕ) := 20*e

def fee (e : ℕ) : ℝ := 1/((length e:ℕ):ℝ)

def level (e : ℕ) (N : ℕ → ℕ) := width (length e) N

lemma level_cost (l : Tendsto N u atTop) {e : ℕ} (h : 0 < e) :
    (∀ᶠ i in u,0 < level e N i) ∧ (∀ᶠ i in u,log (level e N i) ≤ fee e*rate N i) := by
  have p : 0 < length e := by unfold length;omega
  have a := (SigmaPackBox.wide l p.ne').eventually (eventually_gt_atTop 0)
  refine ⟨a,?_⟩
  filter_upwards [a] with i s
  have k : (level e N i)^(length e) ≤ N i := (Nat.le_nthRoot_iff p.ne').mp le_rfl
  have v := log_le_nat (pow_pos s _) k
  rw [Nat.cast_pow,Real.log_pow] at v
  rw [fee,div_mul_eq_mul_div,one_mul]
  exact (le_div_iff₀ (by exact_mod_cast p : (0:ℝ)<length e)).mpr
    ((mul_comm _ _).le.trans v)

#print axioms level_cost
end
end SigmaCapacity
