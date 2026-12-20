import SigmaQuintScale
import SigmaBlocksAll

/-! The exact integer growth threshold and the data of a hypothetical counterexample sequence. -/

namespace SigmaQuint
noncomputable section
open Filter Finset
open scoped Classical
variable {n x b d k : ℕ} {u : Ultrafilter ℕ} {N J : ℕ → ℕ}
open SigmaVojta.Orbit (Chain strict_step Allowed)
open ArithmeticFunction
open scoped ArithmeticFunction.sigma
variable {C : ℕ}

def Growth (d : ℕ) :=
  ∃ T : ℕ,∀ j≥ T,∀ x : ℕ → ℕ,Chain x → (∀ i,¬Squarefree (x i)) →
    j^(5*d-1)< x j^d

theorem witnesses (a : 0 < d) (h : ¬Growth d) :
    ∃ (J : ℕ → ℕ) (X : ℕ → ℕ → ℕ), StrictMono J ∧
      (∀ i,Chain (X i)) ∧ (∀ i j,¬Squarefree (X i j)) ∧
      (∀ i,X i (J i) ≤ floor d (J i)^5) := by
  unfold Growth at h
  push Not at h
  choose B m X v q e using h
  let t : ℕ → ℕ := Nat.rec (2^((5*d+1)*(5*d))) fun _ y => B y+1
  have p : StrictMono t := strictMono_nat_of_lt_succ fun i => Nat.lt_succ_of_le (m (t i))
  have b : StrictMono (B ∘ t) := strictMono_nat_of_lt_succ fun i => m (t (i+1))
  refine ⟨B ∘ t,X ∘ t,b,fun i => v _,fun i => q _,?_⟩
  intro i
  have c : 2^((5*d+1)*(5*d)) ≤ t i := p.monotone (Nat.zero_le i)
  exact fifth a (c.trans (m (t i))) (e (t i))

#print axioms witnesses
end
end SigmaQuint
