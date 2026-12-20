import SigmaBorderPaid

/-! A lower-order summand does not alter a positive lower exponent. -/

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
open SigmaPlace (invertible nat_place oust)
variable {A₀ A₁ A₂ A₃ : U u}

lemma scale_of_not_high (h : ¬ High u N α x) : ∃ δ : ℝ,δ<α ∧ Scale u N δ x := by
  unfold High at h
  push Not at h
  obtain ⟨δ,g,v⟩ := h
  refine ⟨δ,g,fun β t => ?_⟩
  filter_upwards [v] with i p
  exact p.le.trans (mul_le_mul_of_nonneg_right t.le (Real.log_natCast_nonneg _))

lemma High.dom (l : Tendsto N u atTop) (h : High u N α x) (p : Scale u N β y)
    (s : 0≤β) (g : β<α) : High u N α (x+y) := by
  by_contra b
  obtain ⟨d,k,j⟩ := scale_of_not_high b
  have w := (j.up (le_max_left d β)).sub l (s.trans (le_max_right ..)) (p.up (le_max_right ..))
  rw [add_sub_cancel_right] at w
  exact (max_lt k g).not_ge (tight l h w)

lemma High.cancel (l : Tendsto N u atTop) (h : High u N α (x*y)) (p : Scale u N β y)
    (n : x≠0) (m : y≠0) : High u N (α-β) x := by
  by_contra b
  obtain ⟨d,k,j⟩ := scale_of_not_high b
  exact (lt_sub_iff_add_lt.mp k).not_ge (tight l h (j.times p n m))

#print axioms scale_of_not_high
#print axioms High.dom
#print axioms High.cancel
end
end SigmaBorder
