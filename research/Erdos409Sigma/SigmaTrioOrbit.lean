import SigmaTrioQuintic

/-! Under the hypotheses of R2.H2, quintic returns in a counterexample force repeated occurrences of three distinct prime factors. -/

namespace SigmaTrio
noncomputable section
open Finset Filter ArithmeticFunction SigmaVojta.Orbit
open scoped ArithmeticFunction.sigma Nat Classical
open SigmaSupercubic (gain_of_dvd step_formula)
variable {a e u v n M L H k i j b d B N : ℕ} {x : ℕ → ℕ}
open SigmaHeavy (Balanced Simple Rough Patch)
open SigmaQuarticMark (Step Start)
variable {q r y t c w : ℕ}

open SigmaHeavy (radius counterexample orbit)

theorem uniform : ∃ K : ℕ,∀ k≥ K,∀ C : ℕ,
    ∃ T : ℕ,∀ n : ℕ,1< n →
      (∀ i a b : ℕ,(fun m : ℕ => σ 1 m - 1)^[i] n=a*b → a.Coprime b →
        a%12 ∈ ({0,1,4,9} : Finset ℕ)) →
      (∃ i : ℕ, Squarefree ((fun m : ℕ => σ 1 m - 1)^[i] n)) ∨
      ∀ j≥ T,orbit n j ≤ C*j^5 →
        let H := radius k j
        Many (H^k) (H^(k+16)) H (orbit n) (j-H^(k+3)) j := by
  obtain ⟨K,q⟩ := quintic
  refine ⟨K,fun k p C => ?_⟩
  obtain ⟨T,h⟩ := q k p C
  refine ⟨T,fun n hn y => or_iff_not_imp_left.mpr ?_⟩
  intro m
  push Not at m
  exact fun j v => h j v _ (counterexample hn y m)

#print axioms uniform
end
end SigmaTrio
