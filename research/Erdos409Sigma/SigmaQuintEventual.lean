import SigmaPinIsolation

/-! A counterexample to the squarefree-iterate step must grow faster than every power of exponent less than five. -/

namespace SigmaQuint
noncomputable section
open Filter Finset
open scoped Classical
variable {n x b d k : ℕ} {u : Ultrafilter ℕ} {N J : ℕ → ℕ}
open SigmaVojta.Orbit (Chain strict_step Allowed)
open ArithmeticFunction
open scoped ArithmeticFunction.sigma
variable {C : ℕ}

theorem growth (d : ℕ) (a : 0< d) : Growth d :=
  SigmaHarvest.growth a (SigmaPin.exclude d)

theorem uniform : Uniform := uniform_of_growth growth

theorem eventual (r : ℝ) (h : r<5) (C : ℝ) :
    ∃ T : ℕ,∀ n : ℕ,1< n →
      (∀ i a b : ℕ,(fun m : ℕ => σ 1 m - 1)^[i] n = a*b → a.Coprime b →
        a % 12 ∈ ({0,1,4,9} : Finset ℕ)) →
      (∃ i : ℕ,Squarefree ((fun m : ℕ => σ 1 m - 1)^[i] n)) ∨
      ∀ j≥ T,C*(j:ℝ)^r < (((fun m : ℕ => σ 1 m - 1)^[j] n):ℝ) :=
  uniform r h C

theorem subsequence {r C : ℝ} (h : r<5) (p : 1< n)
    (w : ∀ i,Allowed ((fun m : ℕ => σ 1 m - 1)^[i] n))
    (q : ∀ T : ℕ,∃ j≥ T,(((fun m : ℕ => σ 1 m - 1)^[j] n):ℝ) ≤ C*(j:ℝ)^r) :
    ∃ i : ℕ,Squarefree ((fun m : ℕ => σ 1 m - 1)^[i] n) :=
  criterion uniform h p w q

#print axioms growth
#print axioms uniform
#print axioms eventual
#print axioms subsequence
end
end SigmaQuint
