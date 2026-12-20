import SigmaBorderLower

/-! Normalised exponents of products and quotients of nonzero values. -/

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

lemma add_log (h : x≠0) (v : y≠0) :
    ∀ᶠ i in u,log ((x*y).rep i:ℝ)=log (x.rep i:ℝ)+log (y.rep i:ℝ) := by
  filter_upwards [rep_mul x y,mk_ne_zero.mp (show liftQ u x.rep≠0 by rwa [mk_rep]),
    mk_ne_zero.mp (show liftQ u y.rep≠0 by rwa [mk_rep])] with i p a b
  rw [p,Rat.cast_mul,Real.log_mul (by exact_mod_cast a) (by exact_mod_cast b)]

lemma Scale.times (i : Scale u N α x) (j : Scale u N β y) (h : x≠0) (k : y≠0) :
    Scale u N (α+β) (x*y) := by
  intro c v
  have p : 0<(c-(α+β))/2 := by linarith only [v]
  filter_upwards [add_log h k,i (α+(c-(α+β))/2) (by linarith only [p]),
    j (β+(c-(α+β))/2) (by linarith only [p])] with n w f g
  linarith only [w,f,g]

lemma High.times (i : High u N α x) (j : High u N β y) (h : x≠0) (k : y≠0) :
    High u N (α+β) (x*y) := by
  intro c v
  have p : 0<(α+β-c)/2 := by linarith only [v]
  filter_upwards [add_log h k,i (α-(α+β-c)/2) (by linarith only [p]),
    j (β-(α+β-c)/2) (by linarith only [p])] with n w f g
  linarith only [w,f,g]

lemma Scale.cancel (i : Scale u N α (x*y)) (j : High u N β y) (h : x≠0) (k : y≠0) :
    Scale u N (α-β) x := by
  intro c v
  have p : 0<(c-(α-β))/2 := by linarith only [v]
  filter_upwards [add_log h k,i (α+(c-(α-β))/2) (by linarith only [p]),
    j (β-(c-(α-β))/2) (by linarith only [p])] with n w f g
  linarith only [w,f,g]

#print axioms add_log
#print axioms Scale.times
#print axioms High.times
#print axioms Scale.cancel
end
end SigmaBorder
