import SigmaFreshEventual

/-! A single fixed exponent above four suffices in the squarefree subsequence criterion. -/

namespace SigmaFresh
noncomputable section
open Filter Finset SigmaDense SigmaLookup SigmaRange
open SigmaTables (Broad plain)
open scoped Classical
variable {u : Ultrafilter ℕ} {N M J p a q b r H y : ℕ → ℕ} {d k n m j i C s : ℕ}
variable {I X : Type} {c : ℕ → I} {P : ℕ → Prop}
open SigmaGaps (Population first pos cut)
open SigmaRewind (Series)
open SigmaVojta.Orbit (Chain strict_step Allowed)
open ArithmeticFunction
open scoped ArithmeticFunction.sigma
variable {X₀ A Q : ℕ → ℕ → ℕ} {a₁ q₁ x x' : ℕ}

theorem subsequence :
    ∃ D : ℕ,0<D ∧ ∀ n : ℕ,1<n →
      (∀ i,Allowed ((fun m : ℕ => σ 1 m-1)^[i] n)) →
      (∃ C : ℕ,∀ T : ℕ,∃ j≥T,((fun m : ℕ => σ 1 m-1)^[j] n)^D ≤ C*j^(4*D+1)) →
      ∃ i : ℕ,Squarefree ((fun m : ℕ => σ 1 m-1)^[i] n) := by
  obtain ⟨D,v,q⟩ := eventual
  refine ⟨D,v,?_⟩
  rintro n p a ⟨C,g⟩
  obtain ⟨T,e⟩ := q C
  obtain ⟨j,t,h⟩ := g T
  exact (e n p a).resolve_right fun f => h.not_gt (f j t)

#print axioms subsequence
end
end SigmaFresh
