import SigmaParcelFinite

/-! It suffices to have simultaneous estimates on a cofinal collection of finite sets. -/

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
variable {I : Type} {R : I → U u → Prop} {c : I → U u}

def Budget (M : ℕ → ℕ) (C : ℝ) (R : I → U u → Prop) :=
  ∀ s : Finset I,∃ t : Finset I,s⊆t ∧ Affordable M C (fun i : t => R i.val)

lemma Budget.finite (b : Budget M C R) (i : I) : (available M (R i)).Nonempty := by
  obtain ⟨t,g,p⟩ := b {i}
  let k : t := ⟨i,g (mem_singleton_self i)⟩
  obtain ⟨c,a,z⟩ := p 1 zero_lt_one
  refine ⟨max 0 (C+1),le_max_left ..,c k,a k,?_⟩
  filter_upwards [z] with j h
  apply (single_le_sum (f:=fun k => height ((c k).rep j)) (fun _ _ => height_nonneg _)
    (mem_univ k)).trans
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.log_natCast_nonneg _))

lemma Budget.bound (l : Tendsto M u atTop) (b : Budget M C R) (s : Finset I) :
    ∑ i∈s,price M (R i)≤ C := by
  obtain ⟨t,g,p⟩ := b s
  have q := p.total l
  rw [sum_coe_sort t (fun i => price M (R i))] at q
  exact (sum_le_sum_of_subset_of_nonneg g (fun i _ _ => nonneg (b.finite i))).trans q

theorem Budget.costs (l : Tendsto M u atTop) (b : Budget M C R) :
    Summable (fun i => price M (R i)) :=
  summable_of_sum_le (fun i => nonneg (b.finite i)) (b.bound l)

theorem Budget.countable (l : Tendsto M u atTop) (b : Budget M C R) :
    {i | 0< price M (R i)}.Countable :=
  by
    refine (b.costs l).countable_support.mono ?_
    intro i h
    exact (show 0<price M (R i) from h).ne'

#print axioms Budget
#print axioms Budget.finite
#print axioms Budget.bound
#print axioms Budget.costs
#print axioms Budget.countable
end
end SigmaParcel
