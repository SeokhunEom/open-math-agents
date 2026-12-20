import SigmaGapsRecurrence
import SigmaGapsCharge

/-! A dense sample of centered orbits with upper growth at most quartic in the limit. -/

namespace SigmaFresh
noncomputable section
open Filter Finset SigmaDense SigmaLookup SigmaRange
open SigmaTables (Broad plain)
open scoped Classical
variable {u : Ultrafilter ℕ} {N M J p a q b r H y : ℕ → ℕ} {d k n m j i C s : ℕ}
variable {I X : Type} {c : ℕ → I} {P : ℕ → Prop}
open SigmaGaps (Population first pos)
open SigmaRewind (Series)
open SigmaVojta.Orbit (Chain)
open ArithmeticFunction
open scoped ArithmeticFunction.sigma
variable {X₀ A Q : ℕ → ℕ → ℕ} {a₁ q₁ x x' : ℕ}

structure Family (u : Ultrafilter ℕ) (N p : ℕ → ℕ) (X : ℕ → ℕ → ℕ) : Prop where
  pop : Population u N p
  same : ∀ i j,N i=N j → X i=X j
  orbit : ∀ i,Chain (X i)
  miss : ∀ i j,¬Squarefree (X i j)
  cap : ∀ k : ℕ,∀ᶠ i in u,X i (N i)^k≤N i^(4*k+1)

abbrev start (p M : ℕ → ℕ) := fun i => p i-2*M i
abbrev len (M : ℕ → ℕ) := fun i => 8*M i+8+2
abbrev last (p M : ℕ → ℕ) := fun i => start p M i+len M i

lemma length (L : Tendsto N u atTop) (h : Dash u N M) : Dash u N (len M) :=
  ((((SigmaRange.const L 8).mul h).add (SigmaRange.const L 8) L).add
    (SigmaRange.const L 2) L)

lemma Family.inside (z : Family u N p X₀) (h : Dash u N M) :
    ∀ᶠ i in u,2*M i≤p i ∧ last p M i≤N i := by
  have s := ((SigmaRange.const z.pop.top 4).mul (length z.pop.top h)) 1
  filter_upwards [s,z.pop.mid] with i g v
  simp only [last,start,len,pow_one] at g ⊢
  omega

lemma Family.limit (z : Family u N p X₀) (h : Dash u N M) :
    ∀ᶠ i in u,X₀ i (start p M i)≤N i^5 := by
  filter_upwards [z.inside h,z.cap 1] with i w e
  rw [pow_one] at e
  exact ((z.orbit i).inc.monotone ((Nat.le_add_right _ _).trans w.2)).trans e

#print axioms length
#print axioms Family.inside
#print axioms Family.limit
end
end SigmaFresh
