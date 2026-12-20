import SigmaFreshRecover
import SigmaFreshFamily

/-! At any comparable level the last state fits the fifth power with room in the limiting exponent. -/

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

lemma Family.lower (z : Family u N p X₀) (c : Close u N J) (k : ℕ) :
    ∀ᶠ i in u,X₀ i (N i)^k ≤ J i^(4*k+2) := by
  filter_upwards [z.cap k,c.near (4*k+1)] with i a b
  exact a.trans b

lemma Family.fifth (z : Family u N p X₀) (c : Close u N J) :
    ∀ᶠ i in u,X₀ i (N i)≤J i^5 := by
  filter_upwards [z.lower c 2] with i a
  apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
  rw [←pow_mul]
  exact a

lemma Family.wide (z : Family u N p X₀) (c : Close u N J)
    (h : Dash u N M) (d : Dash u N b) :
    Broad u J (fun i => X₀ i (start p M i+b i)) := by
  refine SigmaGaps.broad z.pop.full c.cost c.top c.le
    ((h.small z.pop.top).pair (d.small z.pop.top)) (z.inside h) ?_
  intro i j x y e v r
  obtain ⟨a,g⟩ := Prod.mk.inj v
  rw [←z.same i j e] at r
  have q := (z.orbit i).inc.injective r
  apply z.pop.separate _ _ e
  unfold start at q
  omega

#print axioms Family.lower
#print axioms Family.fifth
#print axioms Family.wide
end
end SigmaFresh
