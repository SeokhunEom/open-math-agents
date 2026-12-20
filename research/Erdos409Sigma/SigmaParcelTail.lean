import SigmaParcelCode
import SigmaParcelPrice

/-! One sequence of choices works for every positive label allowance. -/

namespace SigmaParcel
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta SigmaUltralog
open scoped Classical
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open SigmaLookup (rate rate_top)
open Real (log)
variable {u : Ultrafilter ℕ} {M : ℕ → ℕ} {l : Tendsto M u atTop}
variable {n k m j : ℕ} {ε δ C : ℝ}

variable {R : ℕ → U u → Prop} {z : ℕ → ℝ} {c : ℕ → U u}

lemma tail (l : Tendsto M u atTop)
    (p : ∀ i,0≤ z i) (s : Summable z)
    (h : ∀ i,∀ᶠ j in u,height ((c i).rep j)≤ z i*rate M j) (e : 0<δ) :
    ∃ k : ℕ,Fits M δ (fun i => c (i+k)) := by
  obtain ⟨k,g⟩ := ((tendsto_order.mp (tendsto_sum_nat_add z)).2 (δ/12) (by positivity)).exists
  refine ⟨k,collect l _ e ?_⟩
  intro n
  have y : Summable (fun i => z (i+k)) :=
    s.comp_injective (show Function.Injective (fun i : ℕ => i+k) from
      fun _ _ a => Nat.add_right_cancel a)
  have a : (∑ i∈range n,z (i+k)) ≤ δ/12 :=
    (y.sum_le_tsum (range n) fun _ _ => p _).trans g.le
  have r : ∀ᶠ j in u,∀ i∈range n,height ((c (i+k)).rep j) ≤ z (i+k)*rate M j :=
    by rw [eventually_all_finset];exact fun _ _ => h _
  filter_upwards [r] with j b
  apply (sum_le_sum b).trans
  rw [←sum_mul]
  exact mul_le_mul_of_nonneg_right a (Real.log_natCast_nonneg _)

theorem uniform (l : Tendsto M u atTop)
    (a : ∀ i,(available M (R i)).Nonempty)
    (s : Summable fun i => price M (R i)) :
    ∃ c : ℕ → U u,(∀ i,R i (c i)) ∧ ∀ δ : ℝ,0<δ →
      ∃ k : ℕ,Fits M δ (fun i => c (i+k)) := by
  choose f g h using fun i => choose_low (a i)
    (show 0<(1/2:ℝ)^i by positivity)
  refine ⟨f,g,fun _ e => tail l ?_ (s.add summable_geometric_two) h e⟩
  exact fun i => add_nonneg (nonneg (a i)) (by positivity)

#print axioms tail
#print axioms uniform
end
end SigmaParcel
