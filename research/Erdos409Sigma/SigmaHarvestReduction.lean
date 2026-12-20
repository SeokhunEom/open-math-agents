import SigmaHarvestReturn
import SigmaQuintExponents

/-! It suffices to exclude a returning subpower window for every positive denominator. -/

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

def Exclude (d : ℕ) := ∀ {u : Ultrafilter ℕ} {N : ℕ → ℕ} {A Q : ℕ → ℕ → ℕ},
  Tendsto N u atTop → Window u N d A Q → SigmaRepeat.Returns u N A Q → False

theorem growth (a : 0< d) (e : Exclude d) : SigmaQuint.Growth d := by
  by_contra v
  obtain ⟨J,X,h,w,m,b⟩ := SigmaQuint.witnesses a v
  obtain ⟨u,p⟩ := SigmaGaps.population h
  have z : Sample u (J ∘ first) pos d (fun i => X (first i)) :=
    ⟨p,a,fun i j t => congrArg X (h.injective t),fun i => w _,fun i => m _,fun i => b _⟩
  exact e p.top z.window z.returns

theorem sufficient (e : ∀ d,0< d → Exclude d) : SigmaQuint.Uniform :=
  SigmaQuint.uniform_of_growth (fun d a => growth a (e d a))

#print axioms growth
#print axioms sufficient
end
end SigmaHarvest
