import SigmaRecurrenceReject
import SigmaRecurrenceWidth

/-! Bounded-order rational linear recurrences for the two prime coordinates last only logarithmically many transitions in the height bound. -/

namespace SigmaRecurrence
noncomputable section
open Finset Polynomial Module
open scoped Classical NNReal
variable {d p m n k r : ℕ} {z : ℂ} {f g : ℚ[X]} {P : ℤ[X]}
variable {V : Type} [AddCommGroup V] [Module ℚ V] {T : Module.End ℚ V} {v : V}
variable {B : ℕ} {M : Module.End ℚ (Space d)} {x : Space d}
variable {c : Fin (d+1) → ℚ} {L : ℕ} {a q : ℕ → ℕ}
open SigmaTranslatedPrime (state phi Large Cycle)
variable {F G : ℚ[X]} {A Q : ℕ → ℚ[X]} {i j : ℕ}

theorem logarithmic (d : ℕ) : ∃ C : ℕ,0 < C ∧ ∀ᶠ B : ℕ in Filter.atTop,
    ∀ (L : ℕ) (a q : ℕ → ℕ) (c b : Fin (d+1) → ℚ),
      (∀ i ≤ L+d,a i ≤ B ∧ q i ≤ B) →
      (∀ i ≤ L,(a i).Prime ∧ (q i).Prime ∧ C < a i ∧ C < q i) →
      (∀ i < L,a (i+1)*q (i+1)^2+1=(a i+1)*(q i^2+q i+1)) →
      Follows c a L → Follows b q L → L < C*(Nat.log 2 B+1) := by
  let r := d+1
  let C := period r+1+tests r*(2*r)+need r
  refine ⟨C,by unfold C;omega,?_⟩
  filter_upwards [fit_width r (Nat.succ_pos d)] with B v
  intro L a q c b z h s u w
  by_contra! t
  have g : C ≤ L := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans t
  refine reject u w z ?_ s ?_ v ?_
  · intro i p
    obtain ⟨a,b,x,y⟩ := h i p
    have e : period (d+1)+1 ≤ C := by unfold C r;omega
    exact ⟨a,b,e.trans_lt x,e.trans_lt y⟩
  · rw [width,←mul_assoc]
    exact (Nat.mul_le_mul_right _ (show tests r*(2*r) ≤ C by unfold C;omega)).trans t
  exact (show need r ≤ C by unfold C;omega).trans g

#print axioms logarithmic
end
end SigmaRecurrence
