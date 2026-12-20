import SigmaFreshAlbum
import SigmaFreshSelect

/-! Uniform growth beats a fixed exponent strictly greater than four. -/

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

theorem growth :
    ∃ k T : ℕ,∀ j≥T,∀ x : ℕ → ℕ,Chain x → (∀ i,¬Squarefree (x i)) →
      j^(4*(k+1)+1)<x j^(k+1) := by
  by_contra! e
  choose J h X w s t using e
  let a : ℕ → ℕ := Nat.rec 0 fun i y => J i y+1
  let b := fun i => J i (a i)
  have m : StrictMono b := by
    apply strictMono_nat_of_lt_succ
    intro i
    exact h (i+1) (a (i+1))
  obtain ⟨_,g⟩ := chooseFamily (X:=fun i => X i (a i)) m (fun i => w i (a i))
    (fun i => s i (a i)) (fun i => t i (a i))
  exact g.impossible

#print axioms growth
end
end SigmaFresh
