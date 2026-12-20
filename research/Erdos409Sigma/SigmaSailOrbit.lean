import SigmaSailShift

/-! Any counterexample without a strict power improvement at exponent five has a family of broad recoverable runs. -/

namespace SigmaSail
noncomputable section
open Finset Filter SigmaDense SigmaVojta.Orbit
open scoped Classical
open SigmaGaps (first pos)
open SigmaTables (Broad)
variable {u : Ultrafilter ℕ} {M H K J x p : ℕ → ℕ}
open SigmaTables (plain)
open SigmaLookup (Small)
open SigmaRange (Dash)
variable {m : ℕ → ℕ}

def Family (x : ℕ → ℕ) :=
  ∃ (u : Ultrafilter ℕ) (M H K p : ℕ → ℕ) (s : Sample u x M H K p),
    (∀ m : ℕ → ℕ,(∀ᶠ i in u,m i≤ H i) → Broad u M (fun i => x (p i+m i))) ∧
    (∀ m : ℕ → ℕ,Interior u H m → Recovery s.top (states x p m))

theorem family (s : Chain x) (v : Returns x) : Family x := by
  obtain ⟨u,M,H,K,p,r⟩ := sample s v
  exact ⟨u,M,H,K,p,r,fun _ => r.broad,fun _ => r.recover⟩

open ArithmeticFunction
open SigmaHeavy (counterexample orbit)
open scoped ArithmeticFunction.sigma Nat

theorem boundary {n : ℕ} (hn : 1< n)
    (allowed : ∀ i a b : ℕ,(fun m : ℕ => σ 1 m - 1)^[i] n=a*b → a.Coprime b →
      a%12 ∈ ({0,1,4,9} : Finset ℕ)) :
    (∃ i,Squarefree (orbit n i)) ∨
    (∃ d : ℕ,0< d ∧ ∀ᶠ i in atTop,i^(5*d+1)< orbit n i^d) ∨
      Family (orbit n) := by
  by_cases e : ∃ i,Squarefree (orbit n i)
  · exact .inl e
  right
  push Not at e
  by_cases r : Returns (orbit n)
  · exact .inr (family (counterexample hn allowed e) r)
  unfold Returns at r
  push Not at r
  obtain ⟨d,k,m,h⟩ := r
  exact .inl ⟨d,k,eventually_atTop.mpr ⟨m,h⟩⟩

#print axioms Family
#print axioms family
#print axioms boundary
end
end SigmaSail
