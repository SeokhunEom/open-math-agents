import SigmaSequenceFuel

/-! Adjoining a parameter adds its own support cost at most once. -/

namespace SigmaSequence
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded hiding cost
open SigmaVojta hiding ratio
open SigmaUltralog hiding source
open scoped Classical
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open SigmaLookup (rate rate_top)
open Real (log)
variable {u : Ultrafilter ℕ} {M : ℕ → ℕ} {l : Tendsto M u atTop}
variable {n k m j : ℕ} {ε δ C : ℝ}
open IntermediateField OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaTri (cl prior)
open SigmaContact (source output G)
open SigmaQuota (earlier fieldAt line Replaces Cells Family primes enters lower)
open SigmaParcel (Affordable Budget Fits price available)
variable {I A : Type} [LinearOrder I]
variable {S T W : Set (U u)} {x c : I → U u} {z : A → U u}
variable {Q R B Y P : I → ℕ → ℕ} {E F : IntermediateField ℚ (U u)}
variable {a b : U u} {q r : ℕ → ℕ} {v : ℝ}

lemma Fuel.insert (h : Fuel l S v) (p : a∈small (rate_top l)) (t : 0≤ C)
    (d : ∀ᶠ j in u,cost (a.rep j)≤ C*rate M j) : Fuel l (insert a S) (v+C) := by
  refine ⟨?_,?_⟩
  · rintro _ (rfl|e)
    · exact p
    exact h.1 _ e
  intro A _ z b g ε e
  by_cases y : ∃ i,z i=a
  · obtain ⟨i,rfl⟩ := y
    let U₀ := univ.erase i
    have z₀ : Set.range (fun k : ↥U₀ => z k.val)⊆S := by
      rintro _ ⟨k,rfl⟩
      rcases b (Set.mem_range_self k.val) with m|m
      · exact False.elim ((mem_erase.mp k.property).1 (g.injective m))
      exact m
    have r := h.2 z₀ (g.comp _ Subtype.val_injective) ε e
    filter_upwards [r,d] with j o w
    rw [sum_coe_sort U₀ (fun k => cost ((z k).rep j))] at o
    rw [←add_sum_erase _ _ (mem_univ i)]
    unfold U₀ at o
    linarith only [o,w]
  have z₀ : Set.range z⊆S := by
    rintro _ ⟨k,rfl⟩
    exact (b (Set.mem_range_self k)).resolve_left fun w => y ⟨k,w⟩
  filter_upwards [h.2 z₀ g ε e] with j k
  exact k.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.log_natCast_nonneg _))

#print axioms Fuel.insert
end
end SigmaSequence
