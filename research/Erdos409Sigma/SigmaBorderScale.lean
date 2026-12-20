import SigmaCrossGrowthTight
import SigmaForkFlowNoFork

/-! Separate upper bounds on absolute values and numerators from a lower bound on the denominator. -/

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

def Scale (u : Ultrafilter ℕ) (N : ℕ → ℕ) (α : ℝ) (x : U u) :=
  ∀ β : ℝ,α<β → ∀ᶠ i in u,log (x.rep i:ℝ)≤β*rate N i

def Signed (u : Ultrafilter ℕ) (N : ℕ → ℕ) (α : ℝ) (x : U u) :=
  Budget u N α (fun i => (x.rep i).num.natAbs)

def Full (u : Ultrafilter ℕ) (N : ℕ → ℕ) (x : U u) :=
  ∀ η : ℝ,η<1 → ¬Budget u N η (debt x)

lemma Full.lower (v : Full u N x) (h : η<1) :
    ∀ᶠ i in u,η*rate N i<log (debt x i) := by
  by_contra a
  have t := Ultrafilter.eventually_not.mpr a
  apply v η h
  intro d c
  filter_upwards [t] with i b
  exact (le_of_not_gt b).trans (mul_le_mul_of_nonneg_right c.le
    (by unfold rate;apply Real.log_natCast_nonneg))

lemma Scale.up (e : Scale u N α x) (p : α≤β) : Scale u N β x :=
  fun _ h => e _ (p.trans_lt h)

lemma Scale.zero (h : 0≤α) : Scale u N α (0:U u) := by
  intro b t
  filter_upwards [mk_eq_zero.mp (show liftQ u (0:U u).rep=0 by rw [mk_rep])] with i j
  rw [j,Rat.cast_zero,Real.log_zero]
  exact mul_nonneg (h.trans t.le) (Real.log_natCast_nonneg _)

lemma big (h : Full u N x) : x≠0 := by
  intro e
  subst x
  obtain ⟨i,p,m⟩ := ((h.lower (show (0:ℝ)<1 by norm_num)).and
    (mk_eq_zero.mp (show liftQ u (0:U u).rep=0 by rw [mk_rep]))).exists
  rw [debt,m,Rat.den_zero,Nat.cast_one,Real.log_one,zero_mul] at p
  exact lt_irrefl _ p

#print axioms Full.lower
#print axioms Scale.up
#print axioms Scale.zero
#print axioms big
end
end SigmaBorder
