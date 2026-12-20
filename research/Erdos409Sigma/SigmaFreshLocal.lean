import SigmaFreshPartition
import SigmaFreshCaps

/-! Sample-dependent short windows have a nearby level with small relative gain. -/

namespace SigmaFresh
noncomputable section
open Filter Finset SigmaDense SigmaLookup SigmaRange
open SigmaTables (Broad plain)
open scoped Classical
variable {u : Ultrafilter ℕ} {N M J p a q b r H y : ℕ → ℕ} {d k n m j i C s : ℕ}
variable {I X : Type} {c : ℕ → I} {P : ℕ → Prop}
open SigmaGaps (Population first pos cut)
open SigmaRewind (Series)
open SigmaVojta.Orbit (Chain)
open ArithmeticFunction
open scoped ArithmeticFunction.sigma
variable {X₀ A Q : ℕ → ℕ → ℕ} {a₁ q₁ x x' : ℕ}

lemma Family.charge (z : Family u N p X₀) (h : Dash u N M) :
    Dash u N (bill N p M X₀) := by
  apply SigmaGaps.spread (P:=fun i => 2*M i≤p i) (C:=2) (y:=slot N p M X₀)
    z.pop.top z.pop.full (z.listed h)
  · intro i j a b e r d
    have q : start p M i≠start p M j := by
      intro t
      have f := (Prod.mk.inj r).1
      apply d
      apply z.pop.separate _ _ e
      unfold start at t
      omega
    rcases lt_or_gt_of_ne q with w|w
    · exact .inl (z.disjoint e r w)
    exact .inr (z.disjoint e.symm r.symm w)
  filter_upwards [z.inside h,z.pop.top.eventually (eventually_gt_atTop 0)] with i e x
  exact ⟨e.1,SigmaGaps.area x⟩

theorem Family.choose (z : Family u N p X₀) (h : Dash u N M) :
    ∃ J,Close u N J ∧ ∀ᶠ i in u,
      J i*(finalValue X₀ p M i-initial X₀ p M i) < initial X₀ p M i := by
  have w := z.charge h
  refine ⟨_,SigmaGaps.close z.pop.top w,?_⟩
  filter_upwards [SigmaGaps.shorter z.pop.top w] with i e
  exact SigmaGaps.slow (Nat.zero_lt_one.trans ((z.orbit i).gt _)) e

#print axioms Family.charge
#print axioms Family.choose
end
end SigmaFresh
