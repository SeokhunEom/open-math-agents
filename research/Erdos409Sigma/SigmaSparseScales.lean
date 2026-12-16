import SigmaSparseTrace

/-! Choose a fixed strip exponent and primes slightly smaller than the strip width. The width to prime ratio can have arbitrarily small positive exponent. -/

namespace SigmaLabels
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
variable {e t B D H k m n C : ℕ} {A : ℕ → ℕ}

def len (e t : ℕ) := e*(t+4)
def scale (e t n : ℕ) := Nat.nthRoot (len e t) n
def base (e t n : ℕ) := (scale e t n)^t

structure Sizes (e t n C : ℕ) : Prop where
  large : 1 < scale e t n
  cap : C ≤ scale e t n
  lower : base e t n*(scale e t n)^4≤Nat.nthRoot e n
  upper : Nat.nthRoot e n≤base e t n*(scale e t n)^5
  big : n≤ (base e t n)^(10*e)
  small : Nat.nthRoot e n≤n
  fit : (scale e t n)^t≤n

lemma rises (h : 0<e) (t : ℕ) : Tendsto (scale e t) atTop atTop := by
  apply tendsto_atTop.mpr
  intro a
  have v : 0<len e t := by unfold len;positivity
  filter_upwards [eventually_ge_atTop (a^(len e t))] with n g
  exact (Nat.le_nthRoot_iff v.ne').mpr g

lemma power (h : SigmaEnvelope.Cap A) {d : ℕ} (p : 0<d) :
    ∀ᶠ n : ℕ in atTop,(A n)^d ≤ n := by
  filter_upwards [h.moderate d (by positivity),eventually_gt_atTop 0] with n g y
  have r : 0 < (A n:ℝ) := by exact_mod_cast h.pos n
  suffices (A n:ℝ)^d ≤ n by exact_mod_cast this
  rw [←Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow]
  exact g.le

lemma interval (h : 0 < e) (a : 2^len e t ≤ scale e t n) :
    n ≤ (scale e t n)^(len e t+1) := by
  have u : 0<len e t := by unfold len;positivity
  let w := scale e t n
  have g : 1≤w := (one_le_pow₀ (by norm_num : (1:ℕ)≤2)).trans a
  have y : n < (w+1)^len e t := lt_of_not_ge fun z =>
    (Nat.lt_succ_self w).not_ge ((Nat.le_nthRoot_iff u.ne').mpr z)
  calc
    n ≤ (2*w)^len e t := y.le.trans (Nat.pow_le_pow_left (by omega) _)
    _ ≤ w*w^len e t := by rw [mul_pow]; exact Nat.mul_le_mul_right _ a
    _ = w^(len e t+1) := (pow_succ' ..).symm

theorem sizes (h : 0<e) (g : 0<t) (p : SigmaEnvelope.Cap A) :
    ∀ᶠ n in atTop,Sizes e t n (A n) := by
  have u : 0<len e t := by unfold len;positivity
  filter_upwards [(rises h t).eventually (eventually_gt_atTop 1),
    (rises h t).eventually (eventually_ge_atTop (2^len e t)),power p u] with n w f c
  have z := interval h f
  have r : (scale e t n)^len e t ≤ n := Nat.pow_nthRoot_le (Or.inl u.ne')
  have a : 0 < scale e t n := by omega
  refine ⟨w,(Nat.le_nthRoot_iff u.ne').mpr c,?_,?_,?_,(Nat.le_self_pow h.ne' _).trans
    (Nat.pow_nthRoot_le (Or.inl h.ne')),?_⟩
  · apply (Nat.le_nthRoot_iff h.ne').mpr
    rwa [base,←pow_add,←pow_mul,mul_comm]
  · apply le_of_pow_le_pow_left₀ h.ne' (Nat.zero_le _)
    rw [base,←pow_add,←pow_mul]
    exact (Nat.pow_nthRoot_le (Or.inl h.ne')).trans (z.trans (Nat.pow_le_pow_right a
      (by unfold len;nlinarith)))
  · rw [base,←pow_mul]
    exact z.trans (Nat.pow_le_pow_right a (by unfold len;nlinarith))
  exact (Nat.pow_le_pow_right a (show t ≤ len e t by unfold len;nlinarith)).trans r

#print axioms rises
#print axioms power
#print axioms interval
#print axioms sizes
end
end SigmaLabels
