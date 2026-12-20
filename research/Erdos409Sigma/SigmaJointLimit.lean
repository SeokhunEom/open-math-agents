import SigmaJointAverage

/-! Average at a fixed number of slopes before taking the ultrafilter limit. -/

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

lemma limit {η δ : ℝ} {X Y : ℕ → ℚ} (l : Tendsto N u atTop) (p : 0 ≤ η) (h : η < δ)
    (b : ∀ j : ℕ, ∀ᶠ i in u,log (row (X i) (Y i) j).den ≤ η*rate N i) :
    ∀ᶠ i in u,log (joint (X i) (Y i)) ≤ δ*rate N i := by
  obtain ⟨m,w⟩ := exists_nat_gt ((η+1)/(δ-η))
  have s := (div_lt_iff₀ (sub_pos.mpr h)).mp w
  have n : 0 < (m:ℝ) := lt_trans (by positivity) w
  have z : ∀ᶠ i in u,∀ j ∈ range (m+1),log (row (X i) (Y i) j).den ≤ η*rate N i := by
    rw [eventually_all_finset]
    exact fun j _ => b j
  filter_upwards [z,(rate_top l).eventually (eventually_gt_atTop 0),
    (rate_top l).eventually (eventually_ge_atTop ((m:ℝ)*log (Nat.factorial m)))] with i t q r
  apply le_of_mul_le_mul_left _ n
  linarith only [average _ _ _ _ t,r,mul_lt_mul_of_pos_right s q]

#print axioms limit
end
end SigmaJoint
