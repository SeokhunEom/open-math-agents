import SigmaHarvestSubpower

/-! Strict growth makes the sampled state broad, and the array at a return is its exact translate. -/

namespace SigmaHarvest
noncomputable section
open Filter Finset SigmaLookup SigmaRange
open scoped Classical
open SigmaTables (Broad plain)
open SigmaGaps (Population first pos)
open SigmaVojta.Orbit (Chain)
open SigmaFresh (arr bases left right)
open SigmaQuint (Window Offset)
open SigmaPin (limit)
variable {u : Ultrafilter ℕ} {N M J p : ℕ → ℕ} {d k i j : ℕ}
variable {X : ℕ → ℕ → ℕ}

lemma Sample.wide (z : Sample u N p d X) : Broad u N (start X p) := by
  apply SigmaTables.broad_of_full z.pop.full
  refine ⟨Set.univ,Filter.univ_mem,?_⟩
  intro i _ j _ h e
  apply z.pop.separate i j h
  apply (z.orbit i).inc.injective
  unfold start at e
  rwa [←z.same i j h] at e

theorem Sample.window (z : Sample u N p d X) : Window u N d (arr X p) (bases X p) := by
  refine ⟨z.dp,?_,fun j => (z.holds (M:=j.val) j.property).mono fun _ h => h.1⟩
  intro k V v
  filter_upwards [z.wide k V v,z.holds (SigmaRange.const z.pop.top 0)] with i t e
  have y := e.2 0 (Nat.zero_le _)
  rw [Nat.add_zero] at y
  unfold start at t
  rwa [y] at t

lemma Sample.returns (z : Sample u N p d X) : SigmaRepeat.Returns u N (arr X p) (bases X p) := by
  apply z.pop.returns
  intro i j h e a k
  simp only [arr,bases,left,right,z.same j i e,a,add_assoc,add_comm h k,and_self]

#print axioms Sample.wide
#print axioms Sample.window
#print axioms Sample.returns
end
end SigmaHarvest
