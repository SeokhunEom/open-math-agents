import SigmaFreshSupply

/-! The canonical coordinates agree with the forward arrays independently of the chosen window. -/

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

def center (p M : ℕ → ℕ) := fun i => p i-start p M i

lemma forward (X : ℕ → ℕ → ℕ) (p M : ℕ → ℕ) :
    SigmaReach.afterAt (arr X (start p M)) (center p M)=arr X p ∧
    SigmaReach.afterAt (bases X (start p M)) (center p M)=bases X p := by
  have w (i) : start p M i≤p i := Nat.sub_le ..
  constructor <;> funext i j <;>
    simp only [SigmaReach.afterAt,SigmaTrack.tail,arr,bases,left,right,center,←add_assoc,
      Nat.add_sub_of_le (w i)]

lemma Family.returns (z : Family u N p X₀) :
    SigmaRepeat.Returns u N (arr X₀ p) (bases X₀ p) := by
  apply z.pop.returns
  intro i j h e a k
  simp only [arr,bases,left,right,z.same j i e,a,add_assoc,add_comm h k,and_self]

#print axioms forward
#print axioms Family.returns
end
end SigmaFresh
