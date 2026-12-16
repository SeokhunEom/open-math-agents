import SigmaTrackGrowthNarrow

/-! Distinct slow blocks must spend distinct exceptional states. -/

namespace SigmaTrackGrowth
noncomputable section
open Filter Finset ArithmeticFunction SigmaVojta.Orbit
open SigmaTrack (size Good)
open scoped ArithmeticFunction.sigma Nat Classical
variable {x : ℕ → ℕ} {a q n C K N M J L T j i k b r : ℕ} {V : Finset ℕ}

lemma disjoint (m : StrictMono x) {S : Finset ℕ}
    (h : ∀ i∈S,∃ j < L,x (b+i*L+j)∈V) : S.card ≤ V.card := by
  choose! f a g using h
  apply card_le_card_of_injOn (fun i => x (b+i*L+f i)) (fun i e => g i e)
  intro i ei j ej w
  have r := m.injective w
  have k (i j : ℕ) (e : i ∈ S) (t : i < j) : b+i*L+f i < b+j*L+f j := by
    have s := Nat.mul_le_mul_right L t
    rw [Nat.succ_mul] at s
    have := a i e
    omega
  rcases lt_trichotomy i j with t|t|t
  · exact ((k i j ei t).ne r).elim
  · exact t
  exact ((k j i ej t).ne r.symm).elim

#print axioms disjoint
end
end SigmaTrackGrowth
