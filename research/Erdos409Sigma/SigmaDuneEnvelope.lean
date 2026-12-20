import SigmaDuneBand

/-! A nonnegative local upper bound for the loss of every original logarithmic chart. -/

namespace SigmaDune
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta SigmaUltralog ArithmeticJacobian
open scoped Classical
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaLookup (rate rate_top)
open SigmaDouble (Band Rule)
variable {J I A : Type} {a q r M n k K d w : ℕ} {v : Place ℚ}
variable {p b : Place ℚ → ℝ} {ε C B : ℝ}
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {h : ℕ → Place ℚ → ℝ}
open SigmaRank (ld)
open SigmaIncline (Admits)
variable {f g : J → ℚ} {F : Type} [Field F]

def ceiling [Fintype J] (q : ℕ) (g : J → ℚ) (v : Place ℚ) :=
  fee (q:ℚ) v+∑ j,SigmaIncline.earn (g j) v

lemma ceiling_mean [Fintype J] (e : 0< q) (g : J → ℚ) :
    HasMean (ceiling q g) (SigmaUltralog.cost (q:ℚ)+∑ j,height (g j)) :=
  (fee_mean (Nat.cast_ne_zero.mpr e.ne')).add
    (hasMean_sum (s:=univ) (f:=fun j => SigmaIncline.earn (g j)) (fun i _ => SigmaIncline.earn_mean (g i)))

lemma ceiling_nn [Fintype J] (q : ℕ) (g : J → ℚ) (v : Place ℚ) : 0≤ ceiling q g v :=
  add_nonneg (fee_nn ..) (sum_nonneg fun _ _ => le_max_right ..)

lemma ceiling_at [Fintype J] (q : ℕ) {z : ℝ}
    (e : ∃ j,z+fee (f j) v≤ log (v.abv (g j))) : z+fee (q:ℚ) v≤ ceiling q g v := by
  obtain ⟨j,p⟩ := e
  have t : z≤ SigmaIncline.earn (g j) v :=
    (le_add_of_nonneg_right (fee_nn _ _)).trans (p.trans (le_max_left ..))
  rw [add_comm]
  exact add_le_add le_rfl (t.trans (single_le_sum
    (f:=fun i => SigmaIncline.earn (g i) v) (fun _ _ => le_max_right ..) (mem_univ j)))

#print axioms ceiling_mean
#print axioms ceiling_nn
#print axioms ceiling_at
end
end SigmaDune
