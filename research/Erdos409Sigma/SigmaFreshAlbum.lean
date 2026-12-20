import SigmaFreshSeries
import SigmaFreshTranslate

/-! A dense sample of slowly growing orbits gives all short prime windows and hence a contradiction. -/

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

theorem Family.album (z : Family u N p X₀) :
    Album u N (arr X₀ p) (bases X₀ p) := by
  refine ⟨z.pop.top,?_⟩
  intro b d
  obtain ⟨M,h⟩ := horizon z.pop.top d
  obtain ⟨J,c,e⟩ := z.supply h.short
  refine ⟨J,c,z.make c h e,center p M,⟨?_,?_⟩,h.large,(forward X₀ p M).1,(forward X₀ p M).2⟩
  · filter_upwards [c.le,h.fence] with i s v
    exact (fence_le s).trans v
  filter_upwards [z.inside h.short] with i w
  change 2*M i≤p i-(p i-2*M i) ∧ 2*(p i-(p i-2*M i))≤5*M i
  omega

theorem Family.impossible (z : Family u N p X₀) : False :=
  SigmaExclude.impossible z.album z.returns

#print axioms Family.album
#print axioms Family.impossible
end
end SigmaFresh
