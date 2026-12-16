import SigmaBandScale
import SigmaBandPrecision

/-! The two successive coordinate margins control the height of the transition scale. -/

namespace SigmaBand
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

theorem Segment.height_bound (e : Segment a q r b z c P Q)
    (k : η<δ) (s₀ : margin u N η a q r) (s₁ : margin u N η b r z)
    (n : factor P Q r b z≠0) : narrowAt u N δ (factor P Q r b z) := by
  have p : area P Q r b r≠0 := fun g => n (by rw [SigmaSharp.factor,g,zero_div])
  filter_upwards [precise e.toWindow k s₀ e.b_mem e.next p,s₁,e.no_loss,
    e.represent,e.step',(rate_top l).eventually (eventually_gt_atTop 0),
    mk_ne_zero.mp (show liftQ u (area P Q r b r).rep≠0 by rwa [mk_rep])] with i s t d g v w n
  have h := divide_num g.1 d v.dst.qp.pos n
  change log ((factor P Q r b z).rep i).num.natAbs =
    log ((area P Q r b r).rep i).num.natAbs-rate z i at h
  rw [height_log,d]
  rcases le_total ((factor P Q r b z).rep i).num.natAbs ((area P Q r b r).rep i).den with a|a
  · rw [max_eq_right a]
    exact s.1
  rw [max_eq_left a]
  linarith only [s.2,t,h]

#print axioms Segment.height_bound
end
end SigmaBand
