import SigmaBorderUnique

/-! Uniform logarithmic denominator bounds on all positive powers imply regularity. -/

namespace SigmaThird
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

open SigmaBorder (High Scale subpower Order phi_nz base_reg enter 
    no_phi high_nat scale_base frozen_div frozen_phi budget_height level)
variable {α β γ : ℝ} {f g h : U u} {R D₁ D₂ : Partial l} {n : ℕ}

lemma log_power (x : U u) (n : ℕ) : ∀ᶠ i in u,
    SigmaDenominators.cost ((x^n).rep i) = n*SigmaDenominators.cost (x.rep i) := by
  have h := eventually_rep_mk u (x.rep^n)
  rw [map_pow,mk_rep] at h
  filter_upwards [h] with i m
  rw [m,Pi.pow_apply,SigmaDenominators.cost,Rat.den_pow,Nat.cast_pow,Real.log_pow]
  rfl

lemma subden (l : Tendsto N u atTop) (p : ∀ n : ℕ,∀ᶠ i in u,
    SigmaDenominators.cost ((x^n).rep i)≤α*rate N i) : x∈regular l := by
  apply mem_regular.mpr
  intro δ s
  obtain ⟨m,e⟩ := exists_nat_gt (α/δ)
  have i := (div_lt_iff₀ s).mp e
  filter_upwards [p m,log_power x m,(rate_top l).eventually (eventually_gt_atTop 0)] with j k v w
  rw [v] at k
  apply le_of_not_gt
  intro g
  have t := mul_le_mul_of_nonneg_left g.le (Nat.cast_nonneg (α:=ℝ) m)
  linarith only [k,mul_lt_mul_of_pos_right i w,t]

lemma certain (p : ∀ n : ℕ,x^n*y∈regular l)
    (z : ∀ᶠ i in u,SigmaDenominators.cost ((y⁻¹).rep i)≤α*rate N i)
    (n : y≠0) : x∈regular l := by
  apply subden l (α:=1+α)
  intro k
  have t := mem_regular.mp (p k) 1 zero_lt_one
  have e := rep_mul (x^k*y) (y⁻¹)
  rw [mul_inv_cancel_right₀ n] at e
  filter_upwards [z,t,e] with i g h m
  have u := cost_dvd (Rat.mul_den_dvd ((x^k*y).rep i) ((y⁻¹).rep i))
  rw [m]
  linarith only [u,g,h]

#print axioms log_power
#print axioms subden
#print axioms certain
end
end SigmaThird
