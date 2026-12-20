import SigmaBorderScale

/-! A denominator of full size bounds the real size of the same probe. -/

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

lemma signed_rep (x : U u) (n : x≠0) :
    ∀ᶠ i in u,log ((x.rep i).num.natAbs:ℝ) =
      log (debt x i) + log (x.rep i:ℝ) := by
  filter_upwards [mk_ne_zero.mp (show liftQ u x.rep≠0 by rwa [mk_rep])] with i h
  rw [SigmaSharp.signed _ h,den_eq]
  rfl

lemma Full.control (v : Full u N x) (k : Signed u N (α+1) x) :
    Scale u N α x := by
  intro β t
  have d : 1-(β-α)/2<1 := by linarith only [t]
  have j : α+1<α+1+(β-α)/2 := by linarith only [t]
  filter_upwards [v.lower d,k _ j,signed_rep x (big v)] with i a b c
  rw [c] at b
  linarith only [a,b]

lemma extract (h : Budget u N η (both x y)) : Budget u N η (debt y) := by
  intro δ k
  filter_upwards [h _ k] with i s
  exact (log_le_nat (SigmaCombine.pos _ _) (Nat.le_of_dvd (SigmaCombine.both_pos _ _ i)
    (Nat.dvd_lcm_right _ _))).trans s

lemma join_right (l : Tendsto N u atTop) (p : 0≤η)
    (h : ∀ j : ℕ,Budget u N η (debt (x+(j:U u)*y))) : Budget u N η (debt y) :=
  extract (SigmaCombine.pair_bound l p h)

#print axioms signed_rep
#print axioms Full.control
#print axioms extract
#print axioms join_right
end
end SigmaBorder
