import SigmaQuintReal

/-! A common threshold in the starting value for every exponent strictly less than five. -/

namespace SigmaQuint
noncomputable section
open Filter Finset
open scoped Classical
variable {n x b d k : ℕ} {u : Ultrafilter ℕ} {N J : ℕ → ℕ}
open SigmaVojta.Orbit (Chain strict_step Allowed)
open ArithmeticFunction
open scoped ArithmeticFunction.sigma
variable {C : ℕ}

def Uniform :=
  ∀ r : ℝ,r<5 → ∀ C : ℝ,∃ T : ℕ,∀ n : ℕ,1< n →
      (∀ i,Allowed ((fun m : ℕ => σ 1 m - 1)^[i] n)) →
      (∃ i : ℕ, Squarefree ((fun m : ℕ => σ 1 m - 1)^[i] n)) ∨
      ∀ j≥ T,C*(j:ℝ)^r < (((fun m : ℕ => σ 1 m - 1)^[j] n):ℝ)

theorem uniform_of_growth (g : ∀ d,0< d → Growth d) : Uniform := by
  intro r h C
  obtain ⟨d,a,e⟩ := denominator h
  obtain ⟨m,t⟩ := exists_nat_gt C
  obtain ⟨T,w⟩ := amplify a (g (d*2) (by omega)) (m^d)
  refine ⟨max T 1,?_⟩
  intro n hn y
  refine (w n hn y).imp_right ?_
  intro v j b
  have p : 0< j := le_of_max_le_right b
  apply (mul_le_mul_of_nonneg_right t.le (by positivity)).trans_lt
  exact real_estimate e p (v _ (le_of_max_le_left b))

theorem criterion (g : Uniform) {r C : ℝ} (a : r<5) (p : 1< n)
    (w : ∀ i,Allowed ((fun m : ℕ => σ 1 m - 1)^[i] n))
    (q : ∀ T : ℕ,∃ j≥ T,(((fun m : ℕ => σ 1 m - 1)^[j] n):ℝ) ≤ C*(j:ℝ)^r) :
    ∃ i : ℕ, Squarefree ((fun m : ℕ => σ 1 m - 1)^[i] n) := by
  obtain ⟨T,f⟩ := g r a C
  obtain ⟨j,b,c⟩ := q T
  exact (f n p w).resolve_right fun v => c.not_gt (v j b)

#print axioms uniform_of_growth
#print axioms criterion
end
end SigmaQuint
