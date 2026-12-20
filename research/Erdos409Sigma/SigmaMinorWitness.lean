import SigmaMinorRows
import SigmaMinorEstimate

/-! A bounded integral test set supplies independent integer witnesses or a common equation. -/

namespace SigmaMinor
noncomputable section
open Filter Finset Module Matrix SigmaProbes SigmaCoarse
open scoped Classical Matrix
variable {p m n k B : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
variable {x y a : I → ℚ} {M : Matrix I I ℚ} {H : Matrix I I ℤ}

def Bounded (B : ℕ) (x : I → ℚ) := ∀ i,∃ m : ℤ,m.natAbs≤ B ∧ x i=m

def Rich (B : ℕ) (S : (I → ℚ) → Prop) :=
  ∃ H : Matrix I I ℤ,H.det≠0 ∧ (∀ i j,(H i j).natAbs ≤ B) ∧ ∀ i,S ((mat H).row i)

theorem witness (B : ℕ) (S : (I → ℚ) → Prop) :
    Rich B S ∨ ∃ b : I → ℚ,b≠0 ∧ ∀ x,Bounded B x → S x → form b x=0 := by
  rcases dual {x : I → ℚ | Bounded B x ∧ S x} with ⟨M,d,v⟩|⟨b,n,m⟩
  · left
    choose f a u using fun i => (v i).1
    let H : Matrix I I ℤ := Matrix.of f
    have e : M=mat H := Matrix.ext fun i j => u i j
    refine ⟨H,?_,a,?_⟩
    · rw [e,determinant] at d
      exact Int.cast_ne_zero.mp d
    rw [←e]
    exact fun i => (v i).2
  exact Or.inr ⟨b,n,fun x t w => m x ⟨t,w⟩⟩

#print axioms witness
end
end SigmaMinor
