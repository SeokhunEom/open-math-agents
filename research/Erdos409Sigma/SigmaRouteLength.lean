import SigmaRoutePopulation

/-! Prime-pair chains in a box have length less than every fixed positive power of its endpoint. -/

namespace SigmaRoute
noncomputable section
open Filter Finset SigmaLookup SigmaRange
open scoped Classical
open SigmaTables (Broad plain)
open SigmaGaps (Population pos)
open SigmaQuint (Offset origin floor)
open SigmaHarvest (start stop code bill slot)
variable {u : Ultrafilter ℕ} {N M J p : ℕ → ℕ} {d k i j n B : ℕ}
variable {X A Q : ℕ → ℕ → ℕ} {a q : ℕ → ℕ}

theorem length (d : ℕ) (e : 0< d) :
    ∃ T : ℕ,∀ n≥ T,∀ a q : ℕ → ℕ,¬Chain 0 (n^d) n a q := by
  by_contra h
  push Not at h
  choose R g A Q y using h
  let s : ℕ → ℕ := Nat.rec 0 fun _ v => R v+1
  have t : StrictMono (R ∘ s) := strictMono_nat_of_lt_succ fun i => g (s (i+1))
  obtain ⟨u,w⟩ := SigmaGaps.population t
  have v : Grid u ((R ∘ s) ∘ SigmaGaps.first) pos d
      (A ∘ s ∘ SigmaGaps.first) (Q ∘ s ∘ SigmaGaps.first) := by
    refine ⟨w,?_,fun i => y _⟩
    intro i j k
    have a : SigmaGaps.first i=SigmaGaps.first j := t.injective k
    simp only [Function.comp_apply,a,and_self]
  exact v.impossible e

theorem bound (d : ℕ) (e : 0< d) :
    ∃ T : ℕ,∀ n≥ T,∀ B : ℕ,∀ a q : ℕ → ℕ,Chain 0 B n a q → n^d< B := by
  obtain ⟨T,h⟩ := length d e
  exact ⟨T,fun n t _ a q u => lt_of_not_ge fun r => h n t a q (u.shrink le_rfl r le_rfl)⟩

#print axioms length
#print axioms bound
end
end SigmaRoute
