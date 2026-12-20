import SigmaPackBoxWidth

/-! The joint denominator times the seven height factors stays smaller than the scale. -/

namespace SigmaClean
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
open SigmaPackBox (Low Fit width controlled)
open SigmaJoint (rel scalar)
open SigmaCombine (Budget both debt)
open SigmaCorrespondence (phi)
variable {B K : ℕ → ℕ} {k : ℕ} {ε : ℝ}

lemma reserve (l : Tendsto N u atTop) (e : η+11*ε < 1)
    (v : ∀ᶠ i in u,log (K i) ≤ ε*rate N i) (h : Budget u N (η+4*ε) M)
    (m : ∀ i,0 < M i) (p : ∀ᶠ i in u,0 < K i) :
    ∀ᶠ i in u,8*(M i*(K i)^7) < N i := by
  obtain ⟨δ,k,s⟩ := exists_between (show η+4*ε < 1-7*ε by linarith only [e])
  filter_upwards [v,p,h δ k,l.eventually (eventually_gt_atTop 0),
    (rate_top l).eventually (eventually_gt_atTop (log 8/(1-7*ε-δ)))] with i b c d a j
  have w := (div_lt_iff₀ (sub_pos.mpr s)).mp j
  apply lt_of_not_ge
  intro y
  have z := log_le_nat a y
  have n := m i
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Real.log_mul (by norm_num) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_pow] at z
  push_cast at z
  unfold rate at b d w
  linarith only [z,b,d,w]

#print axioms reserve
end
end SigmaClean
