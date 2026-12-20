import SigmaBorderGrid

/-! At subpower denominator, a nonnegative real cutoff is also a height cutoff. -/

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

def level (N : ℕ → ℕ) (α : ℝ) := fun i => α*rate N i

lemma sized (h : boundedHeight l (level N α) x) : Scale u N α x := by
  intro β v
  filter_upwards [h.2 (β-α) (sub_pos.mpr v)] with i t
  dsimp [level] at t
  have d := log_abs (x.rep i)
  rw [den_eq] at d
  linarith only [d,cost_pos (x.rep i),t]

lemma budget_height (l : Tendsto N u atTop) (p : 0≤α) (h : x∈regular l)
    (v : Scale u N α x) : boundedHeight l (level N α) x := by
  refine ⟨h,fun ε w => ?_⟩
  have a := half_pos w
  filter_upwards [SigmaSharp.negligible h _ a,v (α+ε/2) (by linarith only [a]),
    (rate_top l).eventually (eventually_ge_atTop 0)] with i f g n
  rw [split_height,size,level,add_max,sub_le_iff_le_add,max_le_iff]
  constructor
  · linarith only [f,mul_nonneg p n,mul_nonneg w.le n]
  · linarith only [f,g]

lemma size_nat (h : Budget u N α a) : Scale u N α (variableAt u a) := by
  intro β v
  filter_upwards [h _ v,eventually_rep_mk u (fun i => (a i:ℚ))] with i t j
  change (variableAt u a).rep i=(a i:ℚ) at j
  rw [j,Rat.cast_natCast]
  exact t

#print axioms sized
#print axioms budget_height
#print axioms size_nat
end
end SigmaBorder
