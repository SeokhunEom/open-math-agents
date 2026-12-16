import SigmaProductGrowthOrbit
import SigmaProductGrowthGain

/-! Uniform eventual growth beats every fixed multiple at all exponents strictly below thirteen quarters. -/

namespace SigmaProductGrowth
noncomputable section
open Filter Finset ArithmeticFunction SigmaVojta.Orbit
open SigmaTrack (size)
open SigmaTrackGrowth (length total disjoint saving)
open SigmaSeries (Good)
open scoped ArithmeticFunction.sigma Nat Classical
variable {x : ℕ → ℕ} {a q n C K N M J L T j i k b r α β γ : ℕ} {V : Finset ℕ}

theorem eventual (h : 4*α < β) (C : ℕ) :
    ∃ J : ℕ, ∀ n : ℕ,1<n →
      (∀ i a b : ℕ, (fun m : ℕ => σ 1 m - 1)^[i] n = a * b → a.Coprime b →
        a % 12 ∈ ({0, 1, 4, 9} : Finset ℕ)) →
      (∃ i : ℕ, Squarefree ((fun m : ℕ => σ 1 m - 1)^[i] n)) ∨
      ∀ j ≥ J, C*j^(3*β+α) < ((fun m : ℕ => σ 1 m - 1)^[j] n)^β := by
  obtain ⟨K,_,g⟩ := orbit (show 4*(9*α+2)<9*β by omega)
  obtain ⟨J,t⟩ := eventually_atTop.mp (saving K (3*(9*β)+(9*α+2)))
  refine ⟨max J (C^9),?_⟩
  intro n a b
  exact (g n a b).imp_right fun r j u => gain C (r j) (le_of_max_le_right u)
    (t j (le_of_max_le_left u))

theorem subsequence {n : ℕ} (hn : 1 < n)
    (allowed : ∀ i,Allowed ((fun m : ℕ => σ 1 m - 1)^[i] n))
    (p : 4*α < β) (C : ℕ)
    (low : ∀ J : ℕ,∃ j ≥ J,((fun m : ℕ => σ 1 m - 1)^[j] n)^β ≤ C*j^(3*β+α)) :
    ∃ i : ℕ,Squarefree ((fun m : ℕ => σ 1 m - 1)^[i] n) := by
  obtain ⟨J,g⟩ := eventual p C
  obtain ⟨j,e,l⟩ := low J
  exact (g n hn allowed).resolve_right fun h => l.not_gt (h j e)

#print axioms eventual
#print axioms subsequence
end
end SigmaProductGrowth
