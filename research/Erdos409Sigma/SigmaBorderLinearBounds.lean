import SigmaBorderPole

/-! Nonnegative exponent cutoffs support sums, differences and products. -/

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

lemma Scale.add (l : Tendsto N u atTop) (p : 0≤α) (i : Scale u N α x) (j : Scale u N α y) :
    Scale u N α (x+y) := by simpa using (i.plus l p j 1)

lemma Scale.neg (i : Scale u N α x) : Scale u N α (-x) := by
  have h := eventually_rep_mk u (-x.rep)
  rw [map_neg,mk_rep] at h
  intro d k
  filter_upwards [h,i _ k] with j t w
  rw [t,Pi.neg_apply,Rat.cast_neg,Real.log_neg_eq_log]
  exact w

lemma Scale.sub (l : Tendsto N u atTop) (p : 0≤α) (i : Scale u N α x) (j : Scale u N α y) :
    Scale u N α (x-y) := by rw [sub_eq_add_neg];exact i.add l p j.neg

lemma Scale.mul (i : Scale u N α x) (j : Scale u N β y) (p : 0≤γ) (k : α+β≤γ) :
    Scale u N γ (x*y) := by
  by_cases z : x*y=0
  · rw [z];exact Scale.zero p
  obtain ⟨h,w⟩ := not_or.mp (mul_eq_zero.not.mp z)
  exact (i.times j h w).up k

lemma scale_base (v : x∈Base l) : Scale u N 0 x := by
  intro d s
  filter_upwards [mem_little.mp v d s] with n h
  have e := log_abs (x.rep n)
  rw [den_eq] at e
  linarith only [e,cost_pos (x.rep n),h]

lemma Scale.phi (l : Tendsto N u atTop) (i : Scale u N 1 x) :
    Scale u N 2 (phi x) := by
  have z : Scale u N 0 1 := scale_base (l:=l) (one_mem _)
  have p : (0:ℝ)≤2 := by norm_num
  unfold SigmaCorrespondence.phi
  rw [pow_two]
  exact ((i.mul i p (by norm_num)).add l p (i.up (by norm_num))).add l p (z.up p)

#print axioms Scale.add
#print axioms Scale.neg
#print axioms Scale.sub
#print axioms Scale.mul
#print axioms scale_base
#print axioms Scale.phi
end
end SigmaBorder
