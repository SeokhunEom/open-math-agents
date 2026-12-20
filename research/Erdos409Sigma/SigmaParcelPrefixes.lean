import SigmaParcelSummable
import SigmaParcelTail

/-! Arbitrarily long finite tuples may use incompatible choices. A summable bound gives a single infinite tuple. -/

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

variable {W : ℕ → U u → Prop}

def Prefixes (M : ℕ → ℕ) (C : ℝ) (W : ℕ → U u → Prop) :=
  ∀ n : ℕ,Affordable M C (fun i : Fin n => W i.val)

theorem Prefixes.budget (h : Prefixes M C W) : Budget M C W := by
  intro s
  obtain ⟨n,r⟩ := exists_nat_subset_range s
  refine ⟨range n,r,fun ε e => ?_⟩
  obtain ⟨c,t,k⟩ := h n ε e
  let f : ↥(range n) ≃ Fin n :=
    ⟨fun i => ⟨i.val,mem_range.mp i.property⟩,fun i => ⟨i.val,mem_range.mpr i.isLt⟩,
      fun _ => rfl,fun _ => rfl⟩
  refine ⟨c ∘ f,fun i => t (f i),?_⟩
  filter_upwards [k] with j v
  exact (f.sum_comp (fun i => height ((c i).rep j))).trans_le v

theorem Prefixes.compress (l : Tendsto M u atTop) (h : Prefixes M C W) :
    ∃ c : ℕ → U u,(∀ i,W i (c i)) ∧ ∀ δ : ℝ,0<δ →
      ∃ k : ℕ,Fits M δ (fun i => c (i+k)) :=
  uniform l h.budget.finite (h.budget.costs l)

#print axioms Prefixes
#print axioms Prefixes.budget
#print axioms Prefixes.compress
end
end SigmaParcel
