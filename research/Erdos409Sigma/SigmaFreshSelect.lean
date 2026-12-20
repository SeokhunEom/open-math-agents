import SigmaFreshTranslate

/-! A sequence of upper bounds approaching the quartic exponent supplies a centered family. -/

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

lemma relax (v : 0<n) (e : k ≤ m+1) (p : x^(m+1)≤n^(4*(m+1)+1)) :
    x^k≤n^(4*k+1) := by
  apply (Nat.pow_le_pow_iff_left (Nat.succ_ne_zero m)).mp
  rw [←pow_mul,mul_comm k,pow_mul]
  apply (Nat.pow_le_pow_left p k).trans
  rw [←pow_mul,←pow_mul]
  exact Nat.pow_le_pow_right v (by nlinarith)

lemma chooseFamily {X : ℕ → ℕ → ℕ} (g : StrictMono J)
    (s : ∀ i,Chain (X i)) (t : ∀ i j,¬Squarefree (X i j))
    (w : ∀ i,X i (J i)^(i+1)≤J i^(4*(i+1)+1)) :
    ∃ u,Family u (J ∘ first) pos (fun i => X (first i)) := by
  obtain ⟨u,p⟩ := SigmaGaps.population g
  refine ⟨u,p,fun i j e => congrArg X (g.injective e),fun i => s (first i),fun i => t (first i),?_⟩
  intro k
  filter_upwards [p.top.eventually (eventually_ge_atTop (J k)),
    p.top.eventually (eventually_gt_atTop 0)] with i b y
  have e : k≤first i := g.le_iff_le.mp b
  exact relax y (Nat.le_succ_of_le e) (w (first i))

#print axioms relax
#print axioms chooseFamily
end
end SigmaFresh
